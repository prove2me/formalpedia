-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetLogNormDens_proof_dc9f6fff1bc6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:29:04.24375+00:00
-- url     : https://prove2.me/submissions/55d3d15b-7139-4508-9fce-336345f8a469

import Mathlib
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Theorems.hex_73.hex_44.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_log_sqrt_eq_phi_d636fb4ea1c5
import Theorems.hex_68.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_sqSum_ne_zero_524260b39df4
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_analyticAt_sheet_3053da288b28
import Theorems.hex_1a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_leviForm_phi_nonneg_f9953347f1be
import Theorems.hex_05.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_contDiffAt_phi_ce22939b8b91
import Theorems.hex_e7.hex_12.Thm_ReciprocityTheory_AnForm_A_maDens_nonneg_of_posSemidef
import Theorems.hex_df.hex_55.Thm_ReciprocityTheory_AnForm_M_hessC_posSemidef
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
open Matrix ComplexSets
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SheetLogNormDens
theorem _root_.solution : SheetLogNormDens.Statement := by
  intro n d m J A x s T hs hT
  have hsx : s (A *ᵥ x) = x := by
    obtain ⟨_, _, _, _, h, _⟩ := hs
    exact h
  have han := FormIntegralPositivity.analyticAt_sheet hs
  refine ReciprocityTheory.AnForm.A.maDens_nonneg_of_posSemidef _ _ fun k => ?_
  let L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (T k))
  have hL : ∀ z, L z = T k *ᵥ z := fun z => rfl
  have hτ : AnalyticAt ℂ (L ∘ s) (A *ᵥ x) := (L.analyticAt _).comp han
  have hS : sqSum ((L ∘ s) (A *ᵥ x)) ≠ 0 := by
    rw [Function.comp_apply, hsx, hL]
    exact SheetLogNormDensity.sqSum_ne_zero (hT k)
  have hφ : ContDiffAt ℝ 2 phi ((L ∘ s) (A *ᵥ x)) := contDiffAt_phi hS
  have hfun : (fun z => Real.log √(∑ i, ‖(T k *ᵥ z) i‖ ^ 2)) ∘ s = phi ∘ (L ∘ s) := by
    funext y
    simp only [Function.comp_apply, hL]
    exact SheetLogNormDensity.log_sqrt_eq_phi _
  rw [hfun]
  refine ReciprocityTheory.AnForm.M.hessC_posSemidef _ _ (hφ.comp _ hτ.restrictScalars.contDiffAt) fun v => ?_
  rw [ReciprocityTheory.AnForm.levi_comp v hτ hφ]
  exact GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi.leviForm_phi_nonneg hS _
end SheetLogNormDens
end GroundTheory.Heights₂.Heights
