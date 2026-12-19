import Target
import Nondisturbance

open scoped ComplexOrder MatrixOrder

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨3,2,2,by decide,by decide,by decide,Mitra.A,Mitra.B,Mitra.A_obs,Mitra.B_obs,
    Mitra.threshold,Mitra.threshold_pos,Mitra.threshold_lt_one,?_,?_⟩
  · change Mitra.Can (Mitra.noise Mitra.A Mitra.threshold) (Mitra.noise Mitra.B Mitra.threshold) ∨
      Mitra.Can (Mitra.noise Mitra.B Mitra.threshold) (Mitra.noise Mitra.A Mitra.threshold)
    exact Or.inl Mitra.witness_can
  · intro p hp _ h
    change Mitra.Can (Mitra.noise Mitra.A p) (Mitra.noise Mitra.B p) ∨
      Mitra.Can (Mitra.noise Mitra.B p) (Mitra.noise Mitra.A p) at h
    rcases h with h | h
    · exact Mitra.forward_bound p hp h
    · exact False.elim (Mitra.reverse_impossible p hp h)
