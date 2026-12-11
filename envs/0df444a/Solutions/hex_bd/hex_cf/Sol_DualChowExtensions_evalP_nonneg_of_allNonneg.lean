-- Prove2me | solution 1 for DualChowExtensions.evalP_nonneg_of_allNonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:14:09.423785+00:00
-- url     : https://prove2.me/submissions/ea3c5cdb-fe7d-4113-8ff1-f6b411a4422f

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (t : Int) (ht : 0 ≤ t) (p : List Int)
    (h : allNonneg p = true) : 0 ≤ evalP t p := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    unfold allNonneg at h
    have hc_b : decide (0 ≤ c) = true := by
      cases h1 : decide (0 ≤ c)
      · rw [h1] at h; cases h
      · rfl
    have hcs_b : allNonneg cs = true := by
      rw [hc_b] at h; exact h
    have hc : 0 ≤ c := of_decide_eq_true hc_b
    have hcs : 0 ≤ evalP t cs := ih hcs_b
    have hmul : 0 ≤ t * evalP t cs := Int.mul_nonneg ht hcs
    change 0 ≤ c + t * evalP t cs
    omega
