-- Prove2me | solution 1 for GlobalTheory.CompBounds.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:42.854473+00:00
-- url     : https://prove2.me/submissions/cebcb5ed-dc68-4c23-94f2-3ca5d90fa87d

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_42.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBallStatement
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimate
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_CompBounds_sq_add_le
import Theorems.hex_7d.hex_cd.Thm_GlobalTheory_CompBounds_sq_add_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.CompBounds
namespace GlobalTheory.CompBounds
theorem _root_.solution {a b u₁ u₂ P t r S Cf C : ℝ} (hab : a ^ 2 + b ^ 2 = 4 * P * t ^ 2) (hP : 0 ≤ P)
    (hu : u₁ ^ 2 + u₂ ^ 2 ≤ Cf * S) (hS : 0 ≤ S) (hCf : 0 ≤ Cf) (hCfC : Cf ≤ C) (ht : 0 < t)
    (hr₁ : 2 * Real.pi * t ≤ r) (hr₂ : r ≤ 6 * Real.pi * t) (hr₃ : 1 ≤ r) :
    1 / Real.pi * (((-a + u₁) ^ 2 + (-b + u₂) ^ 2) / 4) / r ^ 2 ≤ P + C * S ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      δ * P / (36 * Real.pi ^ 3) - δ * C * S ≤ 1 / Real.pi * (((-a + u₁) ^ 2 + (-b + u₂) ^ 2) / 4) / r ^ 2 := by
  have hπ := Real.pi_gt_three
  have hπ0 := Real.pi_pos
  have hr0 : 0 < r := by nlinarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hrt : 4 * Real.pi ^ 2 * t ^ 2 ≤ r ^ 2 := by nlinarith
  have hrt' : r ^ 2 ≤ 36 * Real.pi ^ 2 * t ^ 2 := by nlinarith
  have hCS : Cf * S ≤ C * S := mul_le_mul_of_nonneg_right hCfC hS
  have hCfS : 0 ≤ Cf * S := mul_nonneg hCf hS
  have eq : ∀ G : ℝ, 1 / Real.pi * (G / 4) / r ^ 2 = G / (4 * Real.pi * r ^ 2) := by
    intro G; field_simp; try ring
  rw [eq]
  have hden : 0 < 4 * Real.pi * r ^ 2 := by positivity
  constructor
  · rw [div_le_iff₀ hden]
    have h1 := sq_add_le (-a) u₁
    have h2 := sq_add_le (-b) u₂
    have hπ3 : 1 ≤ Real.pi ^ 3 := by nlinarith
    have A1 : 8 * P * t ^ 2 ≤ 4 * Real.pi * r ^ 2 * P := by
      have : 16 * Real.pi ^ 3 * t ^ 2 ≤ 4 * Real.pi * r ^ 2 := by nlinarith
      nlinarith [mul_nonneg hP (sq_nonneg t)]
    have A2 : 2 * (Cf * S) ≤ 4 * Real.pi * r ^ 2 * (C * S) := by
      have : (2:ℝ) ≤ 4 * Real.pi * r ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · intro δ h0 h1
    rw [le_div_iff₀ hden]
    have g1 := sq_add_ge (-a) u₁ δ h0 h1
    have g2 := sq_add_ge (-b) u₂ δ h0 h1
    have hδP : 0 ≤ δ * P := mul_nonneg h0.le hP
    have B1 : δ * P / (36 * Real.pi ^ 3) * (4 * Real.pi * r ^ 2) ≤ 4 * δ * P * t ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hrt' (by positivity : (0:ℝ) ≤ δ * P * 4 * Real.pi)]
    have B2 : 2 * δ * (Cf * S) ≤ δ * C * S * (4 * Real.pi * r ^ 2) := by
      have : (2:ℝ) ≤ 4 * Real.pi * r ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hCS h0.le, mul_nonneg h0.le (mul_nonneg (le_trans hCfS hCS) (by linarith : (0:ℝ) ≤ 4 * Real.pi * r ^ 2 - 2))]
    have e1 : (-a) ^ 2 = a ^ 2 := by ring
    have e2 : (-b) ^ 2 = b ^ 2 := by ring
    rw [e1] at g1; rw [e2] at g2
    have hu' : 2 * δ * (u₁ ^ 2 + u₂ ^ 2) ≤ 2 * δ * (Cf * S) :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    have hab' : δ * a ^ 2 + δ * b ^ 2 = 4 * δ * P * t ^ 2 := by rw [← mul_add, hab]; ring
    rw [sub_mul]
    linarith
end GlobalTheory.CompBounds
