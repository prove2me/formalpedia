-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integral_longitude_bc5922aa7990
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:56:06.114143+00:00
-- url     : https://prove2.me/submissions/a24cd5a9-a91c-4533-8c76-a72d8ed5f766

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
import Theorems.hex_1f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_inner_spherePoint_19f99427a0bb
import Theorems.hex_7d.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_kernelL_spherePoint_1719f15e55df
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (hK : ZonalKernel.Statement) {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1)
    (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) (hne : c₁ ≠ c₂) (φ₁ : ℝ) :
    IntegrableOn (fun φ₂ => kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ)
        (Ioc 0 (2 * Real.pi)) ∧
      ∫ φ₂ in Ioc 0 (2 * Real.pi), kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ =
        2 * Real.pi * zonalKernel c₁ c₂ := by
  have hcont := continuous_kernelL_spherePoint h₁ h₂ hne φ₁
  refine ⟨hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  have hshift : ∀ φ₂, kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ =
      (fun φ => kernelL ⟪spherePoint c₁ 0, spherePoint c₂ φ⟫_ℝ) (φ₂ - φ₁) := by
    intro φ₂
    simp only [inner_spherePoint, sub_zero]
  have hper : Function.Periodic (fun φ => kernelL ⟪spherePoint c₁ 0, spherePoint c₂ φ⟫_ℝ)
      (2 * Real.pi) := by
    intro φ
    simp only [inner_spherePoint, sub_zero, Real.cos_add_two_pi]
  have e₁ := intervalIntegral.integral_comp_sub_right
    (fun φ => kernelL ⟪spherePoint c₁ 0, spherePoint c₂ φ⟫_ℝ) (a := 0) (b := 2 * Real.pi) φ₁
  have e₂ := hper.intervalIntegral_add_eq (0 - φ₁) 0
  have hk := hK c₁ h₁ c₂ h₂ hne
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [hshift]
  rw [e₁, show 2 * Real.pi - φ₁ = 0 - φ₁ + 2 * Real.pi by ring, e₂, zero_add, ← hk]
  field_simp
end GroundTheory.Heights₂.Heights.FlagBundles
