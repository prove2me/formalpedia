-- Prove2me | solution 1 for GlobalTheory.TiePlace.val_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T11:21:14.225373+00:00
-- url     : https://prove2.me/submissions/d9d04d62-bd64-4e5a-b64f-ab6dfe451702

import Mathlib.RingTheory.Valuation.Basic

set_option autoImplicit false

theorem solution {K : Type} [Field K] (val : AddValuation K (WithTop ℤ)) (z : K) :
    (0 : WithTop ℤ) < val z ↔ z = 0 ∨ ¬ (0 : WithTop ℤ) ≤ val z⁻¹ := by
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      rw [AddValuation.map_inv]
      have hfinite : val z ≠ ⊤ := (AddValuation.ne_top_iff val).2 hz
      cases hv : val z with
      | top => exact (hfinite hv).elim
      | coe a =>
        have ha : 0 < a := by exact_mod_cast (by simpa [hv] using h)
        have hneg : (↑(-a) : WithTop ℤ) < 0 := by
          exact_mod_cast (neg_lt_zero.mpr ha)
        simpa using not_le_of_gt hneg
  · rintro (rfl | h)
    · simp [AddValuation.map_zero]
    · have hlt : val z⁻¹ < 0 := lt_of_not_ge h
      rw [AddValuation.map_inv] at hlt
      have hz : z ≠ 0 := by
        intro hz
        subst z
        simp [AddValuation.map_zero] at hlt
      have hfinite : val z ≠ ⊤ := (AddValuation.ne_top_iff val).2 hz
      cases hv : val z with
      | top => exact (hfinite hv).elim
      | coe a =>
        rw [hv] at hlt
        have hneg : (↑(-a) : WithTop ℤ) < 0 := by
          simpa using hlt
        have ha : 0 < a := by
          exact_mod_cast (neg_lt_zero.mp (by exact_mod_cast hneg : -a < 0))
        exact_mod_cast (by simpa [hv] using ha)

#print axioms solution
