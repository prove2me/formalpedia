-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshEpochsUnboundedFromSpacing
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:30:37.560272+00:00
-- url     : https://prove2.me/submissions/80a32976-2cfa-4ada-a40a-6420e9180d29

import Mathlib
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (d : NNReal)
    (T : Nat → Omega → WithTop NNReal)
    (hd : 0 < d)
    (hT0 : ∀ w, T 0 w = 0)
    (hstep : ∀ j w, T j w + (d : WithTop NNReal) ≤ T (j+1) w) :
    ∀ (w : Omega) (s : WithTop NNReal), s ≠ ⊤ → ∃ j, s < T j w := by
  intro w s hs
  have key : ∀ j : ℕ, (((j : NNReal) * d : NNReal) : WithTop NNReal) ≤ T j w := by
    intro j
    induction j with
    | zero => simp [hT0]
    | succ j ih =>
      refine le_trans ?_ (hstep j w)
      calc (((((j+1 : ℕ) : NNReal) * d : NNReal)) : WithTop NNReal)
          = (((j : NNReal) * d : NNReal) : WithTop NNReal) + (d : WithTop NNReal) := by
            rw [← WithTop.coe_add]; congr 1; push_cast; ring
        _ ≤ T j w + d := by gcongr
  lift s to NNReal using hs
  obtain ⟨j, hj⟩ := Archimedean.arch s hd
  refine ⟨j + 1, lt_of_lt_of_le ?_ (key (j+1))⟩
  rw [WithTop.coe_lt_coe]
  rw [nsmul_eq_mul] at hj
  calc s ≤ (j : NNReal) * d := hj
    _ < ((j + 1 : ℕ) : NNReal) * d := by
      apply mul_lt_mul_of_pos_right _ hd; push_cast; exact lt_add_one _
