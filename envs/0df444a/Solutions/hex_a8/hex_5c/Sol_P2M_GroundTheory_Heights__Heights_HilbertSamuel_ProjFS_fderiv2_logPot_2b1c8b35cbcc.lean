-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv2_logPot_2b1c8b35cbcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:45:36.47865+00:00
-- url     : https://prove2.me/submissions/7dfe8fcf-02a5-477e-bce8-48db7b29535f

import Mathlib
import Definitions.hex_17.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanObjects
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Theorems.hex_23.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_coe_dNCLM_64e3ace8750b
import Theorems.hex_57.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_fderiv_logPot_7512105b8ba8
import Theorems.hex_71.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hasFDerivAt_inv_q_c3f0e0dccceb
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
open scoped ComplexConjugate ENNReal ContDiff Matrix
noncomputable section
variable {N : ℕ}
open ProjFS
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
theorem _root_.solution (z a b : Fin N → ℂ) :
    fderiv ℝ (fderiv ℝ logPot) z a b = (1 + normSqSum z)⁻¹ * dNormSqSum a b -
      ((1 + normSqSum z) ^ 2)⁻¹ * dNormSqSum z a * dNormSqSum z b := by
  rw [fderiv_logPot]
  have hd : HasFDerivAt (dNormSqSum (N := N)) dNCLM z := by
    rw [← coe_dNCLM]; exact dNCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin N → ℂ => (1 + normSqSum y)⁻¹ • dNormSqSum y)
      ((1 + normSqSum z)⁻¹ • dNCLM +
        ((-((1 + normSqSum z) ^ 2)⁻¹) • dNormSqSum z).smulRight (dNormSqSum z)) z :=
    (hasFDerivAt_inv_q z).smul hd
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, coe_dNCLM, smul_eq_mul]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
