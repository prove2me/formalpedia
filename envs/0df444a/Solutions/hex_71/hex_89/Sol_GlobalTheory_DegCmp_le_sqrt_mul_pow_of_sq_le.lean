-- Prove2me | solution 1 for GlobalTheory.DegCmp.le_sqrt_mul_pow_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:18.33714+00:00
-- url     : https://prove2.me/submissions/0fe6787d-c672-4a5c-9d2d-8bd03edd4397

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_37.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDegreeOfNormBound
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.DegCmp
open Polynomial
namespace GlobalTheory.DegCmp
theorem _root_.solution {n : ℕ} (τ : ℕ) (x y C : ℝ) (u : Fin n → ℝ) (hx : 0 ≤ x) (hu : ∀ i, 0 ≤ u i)
    (h : y ^ 2 ≤ C * (∑ i, u i ^ 2) ^ τ) :
    x ^ τ * y ≤ Real.sqrt (max C 0) * (1 + ∑ i, x * u i) ^ τ := by
  have hS : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu i
  have h1 : ∑ i, u i ^ 2 ≤ (∑ i, u i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hu i
  have h0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : y ^ 2 ≤ (Real.sqrt (max C 0) * (∑ i, u i) ^ τ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _), ← pow_mul, mul_comm τ 2, pow_mul]
    exact h.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ h0 h1 τ) (pow_nonneg h0 τ) (le_max_right _ _))
  have h3 : y ≤ Real.sqrt (max C 0) * (∑ i, u i) ^ τ :=
    (abs_le_of_sq_le_sq' h2 (by positivity)).2
  calc x ^ τ * y ≤ x ^ τ * (Real.sqrt (max C 0) * (∑ i, u i) ^ τ) := by gcongr
    _ = Real.sqrt (max C 0) * (∑ i, x * u i) ^ τ := by rw [← Finset.mul_sum, mul_pow]; ring
    _ ≤ Real.sqrt (max C 0) * (1 + ∑ i, x * u i) ^ τ := by
      have : 0 ≤ ∑ i, x * u i := Finset.sum_nonneg fun i _ => mul_nonneg hx (hu i)
      gcongr
      linarith
end GlobalTheory.DegCmp
