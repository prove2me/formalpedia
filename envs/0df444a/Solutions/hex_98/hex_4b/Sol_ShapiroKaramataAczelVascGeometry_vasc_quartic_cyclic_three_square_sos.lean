-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.vasc_quartic_cyclic_three_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:17:08.272323+00:00
-- url     : https://prove2.me/submissions/61f9f7a1-b56c-41a8-a8a9-eea3fbb60c5c

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b c : Int) :
    2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 ∧
    3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  have i1 : 2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 := by grind
  have := sq (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a)
  have := sq (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b)
  have := sq (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c)
  exact ⟨i1, by omega⟩
