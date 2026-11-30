-- Prove2me | solution 1 for Formalism.MainNotions.J.numeric_log_square_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:20:56.986143+00:00
-- url     : https://prove2.me/submissions/a10eaa60-a55a-4565-9221-c6d7870f8b85

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (C C₁ κ : ℝ) (hC : 0 < C) (hC₁ : 0 < C₁) : ∃ x0 : ℝ, ∀ x ≥ x0, 1 < x →
    ∀ ω t : ℝ, 0 ≤ ω → 0 ≤ t →
    ω * Real.log 2 ≤ (Real.log 4 + 2 * (2 + 8 * ε + ε / 100) * Real.log x + 2 * x ^ (ε / 5 + ε / 100)) + 2 * x ^ ε + κ +
      x ^ (ε / 5 + ε / 100) →
    t ≤ C₁ * Real.log (2 * (ω + 3)) ^ 2 +
      (Real.log 4 + 2 * (2 + 8 * ε + ε / 100) * Real.log x + 2 * x ^ (ε / 5 + ε / 100)) →
    C * t ^ 2 ≤ x ^ ε := by
  set a : ℝ := 2 * (2 + 8 * ε + ε / 100) * (100 / ε) with ha
  have ha0 : 0 ≤ a := by positivity
  set E : ℝ := 2 * (8 + a + |κ|) with hE
  have hE0 : 0 ≤ E := by positivity
  set F : ℝ := 2 * E + 6 with hF
  have hF0 : 0 < F := by positivity
  set G : ℝ := |Real.log F| + 100 with hG
  have hG0 : 0 ≤ G := by positivity
  set B : ℝ := C₁ * G ^ 2 + 5 + a with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨x0, h0⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 100)).eventually_ge_atTop (max 1 (C * B ^ 2)))
  refine ⟨x0, fun x hx hx1 ω t hω ht0 hωb ht => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set y : ℝ := x ^ (ε / 100) with hy
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) (h0 x hx)
  have hyC : C * B ^ 2 ≤ y := le_trans (le_max_right _ _) (h0 x hx)
  have hy0 : 0 < y := by linarith
  have e21 : x ^ (ε / 5 + ε / 100) = y ^ 21 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1; push_cast; ring
  have e100 : x ^ ε = y ^ 100 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1; push_cast; field_simp
  have hlogy : Real.log y ≤ y := Real.log_le_self hy0.le
  have hlog : Real.log x ≤ 100 / ε * y := by
    have h1 : Real.log y = ε / 100 * Real.log x := by rw [hy, Real.log_rpow (by linarith)]
    have h3 : Real.log x = 100 / ε * Real.log y := by rw [h1]; field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left hlogy (by positivity)
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hy21 : y ≤ y ^ 21 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 21 := pow_le_pow_right₀ hy1 (by norm_num)
  have h121 : 1 ≤ y ^ 21 := one_le_pow₀ hy1
  have h1100 : 1 ≤ y ^ 100 := one_le_pow₀ hy1
  have h21100 : y ^ 21 ≤ y ^ 100 := pow_le_pow_right₀ hy1 (by norm_num)
  have h221 : y ^ 2 ≤ y ^ 21 := pow_le_pow_right₀ hy1 (by norm_num)
  rw [e21] at hωb ht
  rw [e100] at hωb
  have hLam : Real.log 4 + 2 * (2 + 8 * ε + ε / 100) * Real.log x + 2 * y ^ 21 ≤ (5 + a) * y ^ 21 := by
    have h1 : 2 * (2 + 8 * ε + ε / 100) * Real.log x ≤ a * y := by
      rw [ha, mul_assoc (2 * (2 + 8 * ε + ε / 100))]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : a * y ≤ a * y ^ 21 := mul_le_mul_of_nonneg_left hy21 ha0
    linarith
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hωE : ω ≤ E * y ^ 100 := by
    have h1 : ω * (1 / 2) ≤ ω * Real.log 2 := mul_le_mul_of_nonneg_left hl2 hω
    have h2 : κ ≤ |κ| * y ^ 100 := le_trans (le_abs_self κ) (le_mul_of_one_le_right (abs_nonneg κ) h1100)
    have h3 : (5 + a) * y ^ 21 ≤ (5 + a) * y ^ 100 := mul_le_mul_of_nonneg_left h21100 (by positivity)
    rw [hE]
    linarith
  have hlogω : Real.log (2 * (ω + 3)) ≤ G * y := by
    have h1 : 2 * (ω + 3) ≤ F * y ^ 100 := by rw [hF]; linarith
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (ω + 3)) h1
    rw [Real.log_mul hF0.ne' (by positivity), Real.log_pow] at h2
    have h3 : Real.log F ≤ |Real.log F| * y := le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hy1)
    rw [hG]
    push_cast at h2
    linarith
  have hlogω0 : 0 ≤ Real.log (2 * (ω + 3)) := Real.log_nonneg (by linarith)
  have hr : C₁ * Real.log (2 * (ω + 3)) ^ 2 ≤ C₁ * G ^ 2 * y ^ 21 := by
    have h1 : Real.log (2 * (ω + 3)) ^ 2 ≤ (G * y) ^ 2 := pow_le_pow_left₀ hlogω0 hlogω 2
    have h2 : (G * y) ^ 2 = G ^ 2 * y ^ 2 := by ring
    have h3 : G ^ 2 * y ^ 2 ≤ G ^ 2 * y ^ 21 := mul_le_mul_of_nonneg_left h221 (by positivity)
    calc C₁ * Real.log (2 * (ω + 3)) ^ 2 ≤ C₁ * (G ^ 2 * y ^ 21) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₁.le
      _ = C₁ * G ^ 2 * y ^ 21 := by ring
  have hT : t ≤ B * y ^ 21 := by rw [hB]; linarith
  have hsq : t ^ 2 ≤ (B * y ^ 21) ^ 2 := pow_le_pow_left₀ ht0 hT 2
  rw [e100]
  calc C * t ^ 2 ≤ C * (B * y ^ 21) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
    _ = (C * B ^ 2) * y ^ 42 := by ring
    _ ≤ y * y ^ 42 := mul_le_mul_of_nonneg_right hyC (by positivity)
    _ = y ^ 43 := by ring
    _ ≤ y ^ 100 := pow_le_pow_right₀ hy1 (by norm_num)
end Formalism.MainNotions.J
