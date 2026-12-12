-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n3_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:17:20.510592+00:00
-- url     : https://prove2.me/submissions/84848c1f-4d7f-4f81-b619-539c905fd58f

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) ∧
    27 * (a + b) ^ 2 * c ≤ 4 * (a + b + c) ^ 3 ∧
    (4 * (a + b + c) ^ 3 = 27 * (a + b) ^ 2 * c ↔ a + b = 2 * c) := by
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
  have i1 : 4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) := by grind
  have hp : 0 < 4 * a + 4 * b + c := by
    omega
  have hn := Int.mul_nonneg (sq (a + b - 2 * c)) (Int.le_of_lt hp)
  refine ⟨i1, by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hz : (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h' | h'
    · have := sqz _ h'
      omega
    · omega
  · have h0 : a + b - 2 * c = 0 := by omega
    have h00 : (a + b - 2 * c) ^ 2 = 0 := by rw [h0]; decide
    rw [h00, Int.zero_mul] at i1
    omega
