-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.step_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:26.329195+00:00
-- url     : https://prove2.me/submissions/09b62adf-136d-4895-b017-7ef153804f9e

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_96.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierContinuationDecay
import Theorems.hex_66.hex_9a.Thm_GlobalTheory_CompanionTheory_HalfWeight_mul_exp_le_of_abs_le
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
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution {n₁ n₂ p₁ p₂ c₁ c₂ D y x : ℝ} (m : ℕ) (hD : 0 ≤ D) (hy : 0 ≤ y) (hx : 0 < x)
    (hn₁0 : 0 ≤ n₁) (hn₂0 : 0 ≤ n₂) (hp₁0 : 0 ≤ p₁) (hp₂0 : 0 ≤ p₂)
    (hn₁ : n₁ ≤ 2 * (D + 1) * Real.exp y) (hn₂ : n₂ ≤ 2 * (D + 1) * Real.exp y)
    (hp₁ : p₁ ≤ c₁ * Real.exp (c₁ * y) / x ^ m) (hp₂ : p₂ ≤ c₂ * Real.exp (c₂ * y) / x ^ m) :
    (n₁ * p₁ + n₂ * p₂) / (2 * Real.pi * x) ≤
      (4 * (D + 1) * (|c₁| + |c₂|) + (|c₁| + |c₂|) + 1) *
        Real.exp ((4 * (D + 1) * (|c₁| + |c₂|) + (|c₁| + |c₂|) + 1) * y) / x ^ (m + 1) := by
  set E := |c₁| + |c₂| with hEdef
  have hE : 0 ≤ E := by positivity
  have ht : 0 < x ^ m := pow_pos hx m
  have hexpE := Real.exp_pos (E * y)
  have hexpy := Real.exp_pos y
  set Q := E * Real.exp (E * y) / x ^ m with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hq₁ : p₁ ≤ Q := hp₁.trans (div_le_div_of_nonneg_right
    (mul_exp_le_of_abs_le hy (by rw [hEdef]; linarith [abs_nonneg c₂])) ht.le)
  have hq₂ : p₂ ≤ Q := hp₂.trans (div_le_div_of_nonneg_right
    (mul_exp_le_of_abs_le hy (by rw [hEdef]; linarith [abs_nonneg c₁])) ht.le)
  set P := 2 * (D + 1) * Real.exp y with hP
  have hP0 : 0 ≤ P := by positivity
  have hsum : n₁ * p₁ + n₂ * p₂ ≤ 2 * (P * Q) := by
    have := mul_le_mul hn₁ hq₁ hp₁0 hP0
    have := mul_le_mul hn₂ hq₂ hp₂0 hP0
    linarith
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hden : x ≤ 2 * Real.pi * x := by nlinarith
  have h1 : (n₁ * p₁ + n₂ * p₂) / (2 * Real.pi * x) ≤ 2 * (P * Q) / x := by
    calc (n₁ * p₁ + n₂ * p₂) / (2 * Real.pi * x) ≤ (n₁ * p₁ + n₂ * p₂) / x :=
          div_le_div_of_nonneg_left (by positivity) hx hden
      _ ≤ 2 * (P * Q) / x := div_le_div_of_nonneg_right hsum hx.le
  have h2 : 2 * (P * Q) / x =
      (4 * (D + 1) * E * Real.exp ((E + 1) * y)) / x ^ (m + 1) := by
    have hsplit : Real.exp ((E + 1) * y) = Real.exp (E * y) * Real.exp y := by
      rw [← Real.exp_add]
      ring_nf
    rw [hP, hQ, pow_succ, hsplit]
    field_simp
    <;> ring
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ (pow_pos hx _).le)
  set C := 4 * (D + 1) * E + E + 1 with hC
  have hc1 : 4 * (D + 1) * E ≤ C := by rw [hC]; linarith
  have hc2 : E + 1 ≤ C := by
    have : 0 ≤ 4 * (D + 1) * E := by positivity
    rw [hC]; linarith
  have hexp : Real.exp ((E + 1) * y) ≤ Real.exp (C * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc2 hy)
  exact mul_le_mul hc1 hexp (Real.exp_pos _).le (by linarith)
end GlobalTheory.CompanionTheory.HalfWeight
