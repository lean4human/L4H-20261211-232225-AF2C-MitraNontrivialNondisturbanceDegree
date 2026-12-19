import Target
import Mathlib


open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace Mitra

abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev Obs := Fin 2 → M
abbrev Kraus (r : ℕ) := Fin 2 → Fin r → M

noncomputable def P : M := !![(1/2:ℂ),1/2,0;1/2,1/2,0;0,0,0]
noncomputable def Q : M := diagonal ![1,1/2,0]

noncomputable def A : Obs := fun x => if x=0 then P else 1-P
noncomputable def B : Obs := fun x => if x=0 then Q else 1-Q

noncomputable def noise (O : Obs) (p : ℝ) (x : Fin 2) : M :=
  (p:ℂ) • O x+((1-(p:ℂ))/2) • 1

def eff {r : ℕ} (K : Kraus r) (x : Fin 2) : M := ∑ i, (K x i)ᴴ*K x i
def action {r : ℕ} (K : Kraus r) (T : M) : M :=
  ∑ x,∑ i,(K x i)ᴴ*T*K x i

def Can (O V : Obs) : Prop :=
  ∃ (r : ℕ) (K : Kraus r), (∀ x,eff K x=O x) ∧ (∀ y,action K (V y)=V y)

lemma P_herm : P.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.conjTranspose_apply]

lemma P_proj : P*P=P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Fin.sum_univ_three]

lemma P_psd : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [P_herm.eq,P_proj] at h

lemma P_complement_psd : (1-P).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [(Matrix.isHermitian_one.sub P_herm).eq] at h
  have hp : (1-P)*(1-P)=1-P := by simp only [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,P_proj]; abel
  rwa [hp] at h

lemma Q_psd : Q.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [Q,Complex.nonneg_iff]

lemma Q_complement_psd : (1-Q).PosSemidef := by
  have h : (1-Q)=diagonal ![0,1/2,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.one_apply]
  rw [h]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.nonneg_iff]

lemma A_obs : (∀ x,(A x).PosSemidef) ∧ ∑ x,A x=1 := by
  constructor
  · intro x
    fin_cases x
    · simpa [A] using P_psd
    · simpa [A] using P_complement_psd
  · simp [Fin.sum_univ_two,A]

lemma B_obs : (∀ x,(B x).PosSemidef) ∧ ∑ x,B x=1 := by
  constructor
  · intro x
    fin_cases x
    · simpa [B] using Q_psd
    · simpa [B] using Q_complement_psd
  · simp [Fin.sum_univ_two,B]

lemma noise_sum (O : Obs) (ho : ∑ x,O x=1) (p : ℝ) : ∑ x,noise O p x=1 := by
  rw [Fin.sum_univ_two]
  have hh : O 0+O 1=1 := by simpa [Fin.sum_univ_two] using ho
  unfold noise
  calc
    (p:ℂ) • O 0 + ((1-(p:ℂ))/2) • (1:M) + ((p:ℂ) • O 1 + ((1-(p:ℂ))/2) • (1:M)) =
      (p:ℂ) • (O 0+O 1) + (1-(p:ℂ)) • (1:M) := by module
    _=1 := by rw [hh]; module

lemma action_one {r : ℕ} (K : Kraus r) : action K 1=∑ x,eff K x := by
  simp [action,eff]

lemma action_add {r : ℕ} (K : Kraus r) (C D : M) :
    action K (C+D)=action K C+action K D := by
  simp [action,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

lemma action_sub {r : ℕ} (K : Kraus r) (C D : M) :
    action K (C-D)=action K C-action K D := by
  simp [action,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

lemma action_smul {r : ℕ} (K : Kraus r) (c : ℂ) (C : M) :
    action K (c • C)=c • action K C := by
  simp [action,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

lemma action_unital {r : ℕ} (K : Kraus r) (O : Obs) (p : ℝ)
    (ho : ∑ x,O x=1) (he : ∀ x,eff K x=noise O p x) :
    action K 1=1 := by
  rw [action_one]
  simp_rw [he]
  exact noise_sum O ho p

lemma action_fixed {r : ℕ} (K : Kraus r) (V : Obs) (p : ℝ) (hp : 0<p)
    (h1 : action K 1=1) (hf : ∀ y,action K (noise V p y)=noise V p y) (y : Fin 2) :
    action K (V y)=V y := by
  have h := hf y
  simp only [noise,action_add,action_smul,h1] at h
  have h' := add_right_cancel h
  have hp' : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  exact (smul_right_injective M hp') h'

end Mitra


open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace Mitra

def csq (z : ℂ) : ℝ := z.re^2+z.im^2

lemma csq_nonneg (z : ℂ) : 0 ≤ csq z := by unfold csq; positivity

lemma csq_zero {z : ℂ} (h : csq z=0) : z=0 := by
  have hr : z.re=0 := by unfold csq at h; nlinarith [sq_nonneg z.im]
  have hi : z.im=0 := by unfold csq at h; nlinarith [sq_nonneg z.re]
  exact Complex.ext (by simpa using hr) (by simpa using hi)

lemma conj_mul_re (a b : ℂ) : (star a*b).re=a.re*b.re+a.im*b.im := by
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]

lemma eff_entry {r : ℕ} (K : Kraus r) (x : Fin 2) (a b : Fin 3) :
    eff K x a b=∑ i,∑ j : Fin 3,star (K x i j a)*K x i j b := by
  simp [eff,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]

lemma eff_diag_re {r : ℕ} (K : Kraus r) (x : Fin 2) (a : Fin 3) :
    (eff K x a a).re=∑ i,∑ j : Fin 3,csq (K x i j a) := by
  rw [eff_entry]
  simp only [Complex.re_sum,conj_mul_re,csq]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma action_diag_re {r : ℕ} (K : Kraus r) (w : Fin 3→ℝ) (a : Fin 3) :
    (action K (diagonal fun j => (w j:ℂ)) a a).re =
      ∑ x,∑ i,∑ j : Fin 3,w j*csq (K x i j a) := by
  have hentry (x : Fin 2) (i : Fin r) :
      ((K x i)ᴴ * diagonal (fun j => (w j:ℂ)) * K x i) a a =
        ∑ j : Fin 3,star (K x i j a)*(w j:ℂ)*K x i j a := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  simp only [action,Matrix.sum_apply,hentry,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show star (K x i j a) * (w j:ℂ) * K x i j a =
    (w j:ℂ)*(star (K x i j a)*K x i j a) by ring]
  rw [Complex.mul_re,conj_mul_re]
  simp [csq] <;> ring <;> simp

lemma one_diag_re {r : ℕ} (K : Kraus r) (a : Fin 3) :
    (action K 1 a a).re=∑ x,∑ i,∑ j : Fin 3,csq (K x i j a) := by
  rw [action_one]
  simp only [Matrix.sum_apply,Complex.re_sum,eff_diag_re]

lemma Q_diag_re {r : ℕ} (K : Kraus r) (a : Fin 3) :
    (action K Q a a).re=∑ x,∑ i,(csq (K x i 0 a)+(1/2)*csq (K x i 1 a)) := by
  have h : Q=diagonal (fun j => ((![(1:ℝ),1/2,0] : Fin 3→ℝ) j:ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.diagonal_apply]
  rw [h,action_diag_re]
  simp [Fin.sum_univ_three]

lemma forward_constraints {r : ℕ} (K : Kraus r) (h1 : action K 1=1) (hq : action K Q=Q) :
    (∀ x i, K x i 1 0=0 ∧ K x i 2 0=0) ∧
    (∑ x : Fin 2,∑ i : Fin r,csq (K x i 0 1))≤1/2 := by
  have h00 := one_diag_re K 0
  have h11 := one_diag_re K 1
  have g00 := Q_diag_re K 0
  have g11 := Q_diag_re K 1
  rw [h1] at h00 h11
  rw [hq] at g00 g11
  norm_num [Q,Matrix.one_apply,Fin.sum_univ_three,Finset.sum_add_distrib,Finset.mul_sum] at h00 h11 g00 g11
  simp only [←Finset.mul_sum] at g00 g11
  let X : Fin 3→Fin 3→ℝ := fun j a => ∑ x : Fin 2,∑ i : Fin r,csq (K x i j a)
  have hX (j a : Fin 3) : 0 ≤ X j a := sum_nonneg (fun x _ => sum_nonneg (fun i _ => csq_nonneg _))
  have h0 : X 0 0+X 1 0+X 2 0=1 := by
    simp only [X,Fin.sum_univ_two]
    linarith
  have g0 : X 0 0+(1/2)*X 1 0=1 := by simp only [X,Fin.sum_univ_two]; linarith
  have h2 : X 0 1+(1/2)*X 1 1=1/2 := by simp only [X,Fin.sum_univ_two]; linarith
  have hz1 : X 1 0=0 := by linarith [hX 1 0,hX 2 0]
  have hz2 : X 2 0=0 := by linarith [hX 1 0,hX 2 0]
  have hz (j : Fin 3) (h : X j 0=0) (x : Fin 2) (i : Fin r) : K x i j 0=0 := by
    apply csq_zero
    have hle : csq (K x i j 0)≤X j 0 := by
      unfold X
      apply le_trans (Finset.single_le_sum (fun k _ => csq_nonneg (K x k j 0)) (Finset.mem_univ i))
      exact Finset.single_le_sum (fun y _ => sum_nonneg (fun k _ => csq_nonneg (K y k j 0))) (Finset.mem_univ x)
    rw [h] at hle
    exact le_antisymm hle (csq_nonneg _)
  exact ⟨fun x i => ⟨hz 1 hz1 x i,hz 2 hz2 x i⟩, by linarith [hX 1 1]⟩

lemma forward_each {r : ℕ} (K : Kraus r) (p : ℝ)
    (he : ∀ x,eff K x=noise A p x)
    (hz : ∀ x i,K x i 1 0=0 ∧ K x i 2 0=0) (x : Fin 2) :
    p^2/2 ≤ ∑ i : Fin r,csq (K x i 0 1) := by
  let s : ℝ := if x=0 then p else -p
  have hnorm := eff_diag_re K x 0
  rw [he] at hnorm
  simp only [Fin.sum_univ_three,hz,show csq (0:ℂ)=0 by simp [csq],add_zero] at hnorm
  have hnorm' : (∑ i : Fin r,csq (K x i 0 0))=1/2 := by
    fin_cases x <;> norm_num [noise,A,P,Matrix.one_apply,Matrix.smul_apply,Complex.mul_re] at hnorm ⊢ <;> linarith
  have hcross := congrArg Complex.re (eff_entry K x 0 1)
  rw [he] at hcross
  simp only [Complex.re_sum,Fin.sum_univ_three,hz,star_zero,zero_mul,add_zero,conj_mul_re] at hcross
  have hc : (∑ i : Fin r,((K x i 0 0).re*(K x i 0 1).re+(K x i 0 0).im*(K x i 0 1).im))=s/2 := by
    fin_cases x <;> norm_num [noise,A,P,Matrix.one_apply,Matrix.smul_apply,Complex.mul_re,s] at hcross ⊢ <;> linarith
  have hu : 0 ≤ ∑ i : Fin r,csq (K x i 0 1-(s:ℂ)*K x i 0 0) :=
    sum_nonneg (fun i _ => csq_nonneg _)
  have hpoly (i : Fin r) : csq (K x i 0 1-(s:ℂ)*K x i 0 0) =
      csq (K x i 0 1)+s^2*csq (K x i 0 0)-
      2*s*((K x i 0 0).re*(K x i 0 1).re+(K x i 0 0).im*(K x i 0 1).im) := by
    simp [csq,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    ring
  simp only [hpoly,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hnorm',hc] at hu
  have hs : s^2=p^2 := by dsimp [s]; split <;> ring
  nlinarith

lemma forward_bound (p : ℝ) (hp : 0<p) (h : Can (noise A p) (noise B p)) :
    p ≤ 1/Real.sqrt 2 := by
  rcases h with ⟨r,K,he,hf⟩
  have h1 := action_unital K A p A_obs.2 he
  have hq := action_fixed K B p hp h1 hf 0
  simp [B] at hq
  obtain ⟨hz,hm⟩ := forward_constraints K h1 hq
  have h0 := forward_each K p he hz 0
  have h1' := forward_each K p he hz 1
  rw [Fin.sum_univ_two] at hm
  have hsq : p^2≤1/2 := by linarith
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have heq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  apply (le_div_iff₀ hs).2
  by_contra! hh
  nlinarith [mul_self_nonneg (p*Real.sqrt 2),mul_pos (sub_pos.mpr hh) (show 0<p*Real.sqrt 2+1 by positivity)]

end Mitra


open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace Mitra

lemma action_zero_kraus {r : ℕ} (K : Kraus r) (h : action K 1=0) :
    ∀ x i, K x i=0 := by
  intro x i
  ext j a
  have ht := one_diag_re K a
  rw [h] at ht
  simp only [Matrix.zero_apply,Complex.zero_re] at ht
  apply csq_zero
  have hle : csq (K x i j a) ≤ ∑ x : Fin 2,∑ i : Fin r,∑ j : Fin 3,csq (K x i j a) := by
    refine le_trans (Finset.single_le_sum (fun k _ => csq_nonneg (K x i k a)) (Finset.mem_univ j)) ?_
    refine le_trans (Finset.single_le_sum (fun k _ => sum_nonneg (fun j _ => csq_nonneg (K x k j a))) (Finset.mem_univ i)) ?_
    exact Finset.single_le_sum (fun y _ => sum_nonneg (fun k _ => sum_nonneg (fun j _ => csq_nonneg (K y k j a)))) (Finset.mem_univ x)
  rw [←ht] at hle
  exact le_antisymm hle (csq_nonneg _)

lemma action_sandwich {r : ℕ} (K : Kraus r) (S T : M) :
    action (fun x i => T*K x i*S) 1=Sᴴ * action K (Tᴴ*T)*S := by
  simp only [action,Matrix.mul_one,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [mul_assoc]

lemma complement_proj : (1-P)*(1-P)=1-P := by
  simp only [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,P_proj]
  abel

lemma fixed_projection_commutes {r : ℕ} (K : Kraus r) (h1 : action K 1=1)
    (hp : action K P=P) (x : Fin 2) : eff K x*P=P*eff K x := by
  have hc : action K (1-P)=1-P := by rw [action_sub,h1,hp]
  have hL : action (fun x i => (1-P)*K x i*P) 1=0 := by
    rw [action_sandwich,(Matrix.isHermitian_one.sub P_herm).eq,complement_proj,hc,P_herm.eq]
    simp only [mul_sub,Matrix.mul_one,P_proj,sub_self,Matrix.zero_mul]
  have hR : action (fun x i => P*K x i*(1-P)) 1=0 := by
    rw [action_sandwich,P_herm.eq,P_proj,hp,(Matrix.isHermitian_one.sub P_herm).eq]
    simp only [sub_mul,Matrix.one_mul,P_proj,sub_self,Matrix.zero_mul]
  have hcomm (i : Fin r) : K x i*P=P*K x i := by
    have hL' := action_zero_kraus _ hL x i
    have hR' := action_zero_kraus _ hR x i
    simp only [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,mul_assoc] at hL' hR'
    calc
      K x i*P=P*(K x i*P) := sub_eq_zero.mp hL'
      _=P*K x i := (sub_eq_zero.mp hR').symm
  unfold eff
  simp only [Matrix.sum_mul,Matrix.mul_sum]
  apply sum_congr rfl
  intro i _
  have hstar := congrArg Matrix.conjTranspose (hcomm i)
  simp only [Matrix.conjTranspose_mul,P_herm.eq] at hstar
  calc
    (K x i)ᴴ*K x i*P=(K x i)ᴴ*(K x i*P) := by rw [mul_assoc]
    _=(K x i)ᴴ*(P*K x i) := by rw [hcomm]
    _=P*((K x i)ᴴ*K x i) := by rw [←mul_assoc,←hstar,mul_assoc]

lemma reverse_impossible (p : ℝ) (hp : 0<p) : ¬Can (noise B p) (noise A p) := by
  rintro ⟨r,K,he,hf⟩
  have h1 := action_unital K B p B_obs.2 he
  have hP := action_fixed K A p hp h1 hf 0
  simp [A] at hP
  have h := fixed_projection_commutes K h1 hP 0
  rw [he] at h
  have h01 := congrArg (fun M : M => (M 0 1).re) h
  norm_num [noise,B,Q,P,Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply,
    Fin.sum_univ_three,Complex.mul_re] at h01
  linarith

end Mitra


open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace Mitra

noncomputable def threshold : ℝ := 1/Real.sqrt 2

lemma threshold_pos : 0<threshold := by unfold threshold; positivity

lemma threshold_sq : threshold^2=1/2 := by
  unfold threshold
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma threshold_lt_one : threshold<1 := by nlinarith [threshold_sq]

noncomputable def tailMass (x : Fin 2) : ℝ :=
  if x=0 then (1-threshold)/2 else (1+threshold)/2

lemma tailMass_nonneg (x : Fin 2) : 0≤tailMass x := by
  fin_cases x <;> norm_num [tailMass] <;> linarith [threshold_pos,threshold_lt_one]

noncomputable def tailAmp (x : Fin 2) : ℝ := Real.sqrt (tailMass x)

noncomputable def witnessK : Kraus 3 := fun x i =>
  if i=0 then !![(threshold:ℂ), (if x=0 then (1/2:ℂ) else -1/2),0;0,0,0;0,0,0]
  else if i=1 then !![0,0,0;0,0,0;0,1/2,0]
  else !![0,0,0;0,0,0;0,0,(tailAmp x:ℂ)]

lemma thresh_complex_sq : (threshold:ℂ)^2=1/2 := by
  have h : ((threshold^2:ℝ):ℂ)=((1/2:ℝ):ℂ) := congrArg Complex.ofReal threshold_sq
  push_cast at h
  exact h

lemma tail_complex_sq (x : Fin 2) :
    (tailAmp x:ℂ)^2=(tailMass x:ℂ) := by
  have h : ((tailAmp x^2:ℝ):ℂ)=(tailMass x:ℂ) :=
    congrArg Complex.ofReal (Real.sq_sqrt (tailMass_nonneg x))
  push_cast at h
  exact h

lemma witness_eff (x : Fin 2) : eff witnessK x=noise A threshold x := by
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [eff,witnessK,noise,A,P,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.one_apply,Matrix.conjTranspose_apply,Fin.sum_univ_three,
      ←pow_two,thresh_complex_sq,map_div₀,map_inv₀,map_ofNat,
      tail_complex_sq (0:Fin 2),tail_complex_sq (1:Fin 2)] <;>
    norm_num [tailMass,map_div₀,map_inv₀,map_ofNat] <;> ring

lemma witness_fixed_Q : action witnessK Q=Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [action,witnessK,Q,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.diagonal_apply,Fin.sum_univ_two,
      Fin.sum_univ_three,←pow_two,thresh_complex_sq,map_div₀,map_inv₀,map_ofNat] <;> ring

lemma witness_can : Can (noise A threshold) (noise B threshold) := by
  refine ⟨3,witnessK,witness_eff,?_⟩
  have h1 := action_unital witnessK A threshold A_obs.2 witness_eff
  have hB (y : Fin 2) : action witnessK (B y)=B y := by
    fin_cases y
    · simpa [B] using witness_fixed_Q
    · simp [B,action_sub,h1,witness_fixed_Q]
  intro y
  rw [noise,action_add,action_smul,action_smul,h1,hB]

end Mitra
