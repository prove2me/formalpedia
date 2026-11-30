-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_levi_log_dualNorm_comp_nonneg_b52dfd68c79e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:47:34.645333+00:00
-- url     : https://prove2.me/submissions/ebda4b95-668b-48c9-a373-fae1dd2aef77

import Mathlib
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_06.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBoundaryBound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_08.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_log_dualNorm_eq_818304009a5a
import Theorems.hex_1a.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_regMat_mulVec_ne_zero_94fc18949b0a
import Theorems.hex_1a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_leviForm_phi_nonneg_f9953347f1be
import Theorems.hex_05.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_contDiffAt_phi_ce22939b8b91
import Theorems.hex_73.hex_44.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_log_sqrt_eq_phi_d636fb4ea1c5
import Theorems.hex_68.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_sqSum_ne_zero_524260b39df4
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi CutOffBoundaryBound
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBoundaryBound
namespace GroundTheory.Heights₂.Heights.SliceBoundaryBound
theorem _root_.solution {n D : ℕ} (h : HermNorm n) {τ : (Fin D → ℂ) → Fin n → ℂ}
    {z : Fin D → ℂ} (hτ : AnalyticAt ℂ τ z) (hz : τ z ≠ 0) (ξ : Fin D → ℂ) :
    0 ≤ levi ((fun x => Real.log (h.dualNorm x)) ∘ τ) z ξ := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (FubiniStudyLogRegularization.regMat h 0 1))
  have hL : ∀ x, L x = FubiniStudyLogRegularization.regMat h 0 1 *ᵥ x := fun x => rfl
  have hσ : AnalyticAt ℂ (L ∘ τ) z := (L.analyticAt _).comp hτ
  have hS : sqSum ((L ∘ τ) z) ≠ 0 := by
    rw [Function.comp_apply, hL]
    exact SheetLogNormDensity.sqSum_ne_zero (FubiniStudyLogRegularization.regMat_mulVec_ne_zero h 0 one_pos hz)
  have hfun : (fun x => Real.log (h.dualNorm x)) ∘ τ = phi ∘ (L ∘ τ) := by
    funext y
    simp only [Function.comp_apply, hL]
    rw [FubiniStudyLogRegularization.log_dualNorm_eq]
    exact SheetLogNormDensity.log_sqrt_eq_phi _
  rw [hfun, levi_comp ξ hσ (contDiffAt_phi hS)]
  exact GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi.leviForm_phi_nonneg hS _
end GroundTheory.Heights₂.Heights.SliceBoundaryBound
