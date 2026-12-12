import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  let isObservable := fun (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) =>
    (∀ x, (A x).PosSemidef) ∧
      Finset.univ.sum A = (1 : Matrix (Fin d) (Fin d) ℂ)
  let unsharp := fun (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (p : ℝ) (x : Fin m) =>
    (p : ℂ) • A x + ((1 - (p : ℂ)) / (m : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)
  let canMeasureWithoutDisturbing := fun (d m n : ℕ)
      (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n → Matrix (Fin d) (Fin d) ℂ) =>
    ∃ (r : ℕ) (K : Fin m → Fin r → Matrix (Fin d) (Fin d) ℂ),
      (∀ x, (Finset.univ.sum fun i => Matrix.conjTranspose (K x i) * K x i) = A x) ∧
      (∀ y, (Finset.univ.sum fun x => Finset.univ.sum fun i =>
        Matrix.conjTranspose (K x i) * B y * K x i) = B y)
  let pairIsNondisturbingAt := fun (d m n : ℕ)
      (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n → Matrix (Fin d) (Fin d) ℂ) (p : ℝ) =>
    canMeasureWithoutDisturbing d m n (unsharp d m A p) (unsharp d n B p) ∨
      canMeasureWithoutDisturbing d n m (unsharp d n B p) (unsharp d m A p)
  ∃ d m n : ℕ, 0 < d ∧ 0 < m ∧ 0 < n ∧
    ∃ (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n → Matrix (Fin d) (Fin d) ℂ),
      isObservable d m A ∧ isObservable d n B ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ pairIsNondisturbingAt d m n A B t ∧
          (∀ p : ℝ, 0 < p → p ≤ 1 → pairIsNondisturbingAt d m n A B p → p ≤ t)
