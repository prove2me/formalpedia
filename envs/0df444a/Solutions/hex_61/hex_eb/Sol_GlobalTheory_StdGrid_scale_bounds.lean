-- Prove2me | solution 1 for GlobalTheory.StdGrid.scale_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:32:34.204154+00:00
-- url     : https://prove2.me/submissions/e97d2ac6-8958-4049-9c88-29b2ab9d6170

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InterlaceHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S.ThB
open GlobalTheory GlobalTheory.StdGrid
namespace GlobalTheory.StdGrid
theorem _root_.solution {Ch b ka T : ℝ} (r : ℕ) (hb : 1 ≤ b) (hka : 0 < ka) (h1 : ka ≤ b ^ Ch) (h2 : ka⁻¹ ≤ b ^ Ch)
    (h3 : 1 ≤ T * (1 / ka) ^ (2 * r)) (h4 : T * (1 / ka) ^ (2 * r) ≤ b ^ (Ch * ((2 * r + 2 : ℕ) : ℝ))) :
    b ^ (-((2 * |Ch|) * ((2 * r + 2 : ℕ) : ℝ))) ≤ T ∧ T ≤ b ^ ((2 * |Ch|) * ((2 * r + 2 : ℕ) : ℝ)) := by
  have hb0 : 0 < b := by linarith
  have hC : Ch ≤ |Ch| := le_abs_self _
  have hC0 : 0 ≤ |Ch| := abs_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hbC : b ^ Ch ≤ b ^ |Ch| := Real.rpow_le_rpow_of_exponent_le hb hC
  have hpow : ∀ x : ℝ, 0 ≤ x → x ≤ b ^ Ch → x ^ (2 * r) ≤ b ^ (|Ch| * ((2 * r + 2 : ℕ) : ℝ)) := by
    intro x hx hxb
    calc x ^ (2 * r) ≤ (b ^ |Ch|) ^ (2 * r) := pow_le_pow_left₀ hx (hxb.trans hbC) _
      _ = b ^ (|Ch| * ((2 * r : ℕ) : ℝ)) := by rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hb
        apply mul_le_mul_of_nonneg_left _ hC0
        push_cast; linarith
  have hm : (0 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  set m : ℝ := ((2 * r + 2 : ℕ) : ℝ) with hmdef
  have hk1 := hpow ka hka.le h1
  have hk2 := hpow (1 / ka) (by positivity) (by rwa [one_div])
  have hq : 0 < (1 / ka) ^ (2 * r) := by positivity
  have hT : 0 < T := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hq.le
    linarith
  have hTe : T = T * (1 / ka) ^ (2 * r) * ka ^ (2 * r) := by
    rw [mul_assoc, ← mul_pow, one_div_mul_cancel hka.ne', one_pow, mul_one]
  have hE : 0 < b ^ (|Ch| * m) := Real.rpow_pos_of_pos hb0 _
  constructor
  · have h5 : 1 ≤ T * b ^ (|Ch| * m) := h3.trans (mul_le_mul_of_nonneg_left hk2 hT.le)
    have h6 : b ^ (|Ch| * m) ≤ b ^ ((2 * |Ch|) * m) := by
      apply Real.rpow_le_rpow_of_exponent_le hb
      nlinarith [mul_nonneg hC0 hm]
    have h7 : 1 ≤ T * b ^ ((2 * |Ch|) * m) := h5.trans (mul_le_mul_of_nonneg_left h6 hT.le)
    rw [Real.rpow_neg hb0.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hb0 _)]
    exact h7
  · have h5 : b ^ (Ch * m) ≤ b ^ (|Ch| * m) :=
      Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right hC hm)
    calc T = T * (1 / ka) ^ (2 * r) * ka ^ (2 * r) := hTe
      _ ≤ b ^ (|Ch| * m) * b ^ (|Ch| * m) := mul_le_mul (h4.trans h5) hk1 (by positivity) hE.le
      _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring
end GlobalTheory.StdGrid
