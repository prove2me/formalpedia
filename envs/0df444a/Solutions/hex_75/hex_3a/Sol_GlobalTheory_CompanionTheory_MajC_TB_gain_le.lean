-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.TB.gain_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:33:35.786495+00:00
-- url     : https://prove2.me/submissions/1015516d-6b86-4bd8-996e-6564cd46bfe7

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_5c.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBound
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TB
namespace GlobalTheory.CompanionTheory.MajC.TB
theorem _root_.solution {ε A D E T : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 2 * ε ≤ N) (hA : 0 < A) (hD : 0 < D)
    (hE : 0 < E) (hT : 0 < T) :
    (T * E / (A + T * E)) ^ N * ((1 + T / (D * E)) ^ N)⁻¹ ≤
      (D * E ^ 2 / A) ^ ε * min ((T / √(A * D)) ^ (2 * ε)) ((√(A * D) / T) ^ (2 * ε)) := by
  have hAD : 0 < A * D := mul_pos hA hD
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = √(A * D) := ⟨_, rfl⟩
  rw [← hT₀]
  have hT₀p : 0 < T₀ := hT₀ ▸ Real.sqrt_pos.mpr hAD
  have hsq : T₀ ^ 2 = A * D := by rw [hT₀]; exact Real.sq_sqrt hAD.le
  have hTE : 0 < T * E := mul_pos hT hE
  have hs : (0 : ℝ) ≤ 2 * ε := by positivity
  have hc : 0 < D * E ^ 2 / A := by positivity

  obtain ⟨x, hx⟩ : ∃ x, x = T * E / (A + T * E) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; linarith
  have hxA : x ≤ T * E / A := by
    rw [hx]; exact div_le_div_of_nonneg_left hTE.le hA (by linarith)
  have e1 : (T * E / A) ^ (2 * ε) = (D * E ^ 2 / A) ^ ε * (T / T₀) ^ (2 * ε) := by
    rw [Real.rpow_mul (by positivity), Real.rpow_mul (by positivity), Real.rpow_two, Real.rpow_two,
      ← Real.mul_rpow hc.le (by positivity)]
    congr 1
    rw [div_pow, div_pow, hsq]
    field_simp
  have hxN : x ^ N ≤ (D * E ^ 2 / A) ^ ε * (T / T₀) ^ (2 * ε) := by
    rw [← e1, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hN).trans
      (Real.rpow_le_rpow hx0.le hxA hs)
  have hxN1 : x ^ N ≤ 1 := pow_le_one₀ hx0.le hx1

  obtain ⟨w, hw⟩ : ∃ w, w = T / (D * E) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have e2 : (w⁻¹) ^ (2 * ε) = (D * E ^ 2 / A) ^ ε * (T₀ / T) ^ (2 * ε) := by
    rw [Real.rpow_mul (by positivity), Real.rpow_mul (by positivity), Real.rpow_two, Real.rpow_two,
      ← Real.mul_rpow hc.le (by positivity)]
    congr 1
    rw [hw, div_pow, hsq, inv_pow, div_pow, mul_pow]
    field_simp
  have hwN : ((1 + w) ^ N)⁻¹ ≤ (D * E ^ 2 / A) ^ ε * (T₀ / T) ^ (2 * ε) := by
    rw [← e2, Real.inv_rpow hw0.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hw0 _)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hw0.le (by linarith) hs).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hN)
  have hwN1 : ((1 + w) ^ N)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hwN0 : 0 ≤ ((1 + w) ^ N)⁻¹ := by positivity
  rw [← hx, ← hw, mul_min_of_nonneg _ _ (Real.rpow_nonneg hc.le _)]
  apply le_min
  · exact (mul_le_of_le_one_right (by positivity) hwN1).trans hxN
  · exact (mul_le_of_le_one_left hwN0 hxN1).trans hwN
end GlobalTheory.CompanionTheory.MajC.TB
