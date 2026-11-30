-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.eichler_unit_trace_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:47.422825+00:00
-- url     : https://prove2.me/submissions/8132c82b-aba7-4820-9f6a-56534fefec6b

import Definitions.hex_cc.hex_41.Def_RLT136_LibA

namespace RamanujanLiftTower136.Tower.TU136
open RamanujanLiftTower136.Tower

theorem small_trace (t : OF) (h1 : |tauPlus (t : F)| < 2) (h2 : |tauMinus (t : F)| < 2) :
    t = -1 ∨ t = 0 ∨ t = 1 := by
  have hc := c_spec t
  rw [hc] at h1 h2
  rw [(tau_mk _ _).1] at h1; rw [(tau_mk _ _).2] at h2
  push_cast at h1 h2
  have hs := four_lt_sqrt17
  have hv : cv t = 0 := by
    by_contra hne
    have hv1 : (1 : ℝ) ≤ |(cv t : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have hdiff : |(cv t : ℝ)| * Real.sqrt 17 < 4 := by
      have : (cv t : ℝ) * Real.sqrt 17 =
          ((cu t : ℝ) + (cv t : ℝ) / 2 + (cv t : ℝ) / 2 * Real.sqrt 17) -
          ((cu t : ℝ) + (cv t : ℝ) / 2 - (cv t : ℝ) / 2 * Real.sqrt 17) := by ring
      have hp : |(cv t : ℝ) * Real.sqrt 17| < 4 := by
        rw [this]
        calc _ ≤ |(cu t : ℝ) + (cv t : ℝ) / 2 + (cv t : ℝ) / 2 * Real.sqrt 17| +
              |(cu t : ℝ) + (cv t : ℝ) / 2 - (cv t : ℝ) / 2 * Real.sqrt 17| := abs_sub _ _
          _ < 4 := by linarith
      rwa [abs_mul, abs_of_pos (by linarith : (0:ℝ) < Real.sqrt 17)] at hp
    nlinarith
  rw [hv] at h1
  simp at h1
  have hu : |cu t| < 2 := by
    have : |(cu t : ℝ)| < 2 := h1
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have hcases : cu t = -1 ∨ cu t = 0 ∨ cu t = 1 := by
    rw [abs_lt] at hu; omega
  have ht := OF_eq_lin t
  rw [hv] at ht
  rcases hcases with h | h | h <;> rw [h] at ht <;> simp at ht <;> simp [ht]

theorem trace_mod_four (a b c e : ZMod 4) (hc : c = 0) (hdet : a * e - b * c = 1) : a + e = 2 := by
  subst hc; rw [mul_zero, sub_zero] at hdet; revert a e; decide

theorem small_not_two (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1) : (t : ZMod 4) ≠ 2 := by
  rcases ht with rfl | rfl | rfl <;> decide

end RamanujanLiftTower136.Tower.TU136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ t : OF, |tauPlus (t : F)| < 2 → |tauMinus (t : F)| < 2 → t = -1 ∨ t = 0 ∨ t = 1) ∧
    (∀ a b c e : ZMod 4, c = 0 → a * e - b * c = 1 → a + e = 2) ∧
    (∀ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) → (t : ZMod 4) ≠ 2) :=
  ⟨RamanujanLiftTower136.Tower.TU136.small_trace, RamanujanLiftTower136.Tower.TU136.trace_mod_four,
    RamanujanLiftTower136.Tower.TU136.small_not_two⟩
