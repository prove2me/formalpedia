-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:44:46.978794+00:00
-- url     : https://prove2.me/submissions/9f0913d3-0518-44f3-a763-4e97a0c31eda

import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Theorems.hex_48.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_rdv_of_linear
import Theorems.hex_89.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_hpk_mul_self
import Theorems.hex_4b.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_inv_of_UH
import Theorems.hex_5d.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_inv_mul_of_UH
import Theorems.hex_8b.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_herm_UH
import Theorems.hex_33.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_s_fix
import Theorems.hex_fb.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_dot_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ExponentialSlopeDerivatives Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : MultStatement := by
  intro k r z _
  have hH := hpk_mul_self k r
  refine ⟨?_, ?_, ?_⟩
  · intro y β s hs g hg
    obtain ⟨hsU, hsx⟩ := s_fix k r z s hs
    have hsU' : sᴴ * Hpk k r * s = Hpk k r := hsU
    refine ⟨?_, ?_⟩
    · show star (xOne k r z) ⬝ᵥ (Hpk k r *ᵥ ((s * g) *ᵥ y)) =
        star (xOne k r z) ⬝ᵥ (Hpk k r *ᵥ (g *ᵥ y))
      rw [← Matrix.mulVec_mulVec]
      have := herm_UH hsU' (xOne k r z) (g *ᵥ y)
      rwa [hsx] at this
    · show β ⬝ᵥ ((s * g)⁻¹ *ᵥ xOne k r z) = β ⬝ᵥ (g⁻¹ *ᵥ xOne k r z)
      have hinv : s⁻¹ *ᵥ xOne k r z = xOne k r z := by
        conv_lhs => rw [← hsx]
        rw [Matrix.mulVec_mulVec, inv_mul_of_UH hH hsU', Matrix.one_mulVec]
      rw [Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, hinv]
  · intro y β X g _
    refine ⟨?_, ?_⟩
    · let Lf : Mat k r →ₗ[ℂ] ℂ :=
        { toFun := fun M => star (xOne k r z) ⬝ᵥ (Hpk k r *ᵥ ((g * M) *ᵥ y))
          map_add' := by
            intro A B
            simp [Matrix.mul_add, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
          map_smul' := by
            intro c A
            simp [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul] }
      rw [rdv_of_linear (cMul k r z y) g X X Lf (fun t => rfl)]
      show star (xOne k r z) ⬝ᵥ (Hpk k r *ᵥ ((g * X) *ᵥ y)) =
        star (xOne k r z) ⬝ᵥ (Hpk k r *ᵥ (g *ᵥ (X *ᵥ y)))
      rw [Matrix.mulVec_mulVec y g X]
    · let Lf : Mat k r →ₗ[ℂ] ℂ :=
        { toFun := fun M => β ⬝ᵥ (M *ᵥ (g⁻¹ *ᵥ xOne k r z))
          map_add' := by
            intro A B
            simp only [Matrix.add_mulVec, dotProduct_add]
          map_smul' := by
            intro c A
            simp [Matrix.smul_mulVec, dotProduct_smul] }
      have hf : ∀ t : ℝ, cMulD k r z β (g * NormedSpace.exp ((t : ℂ) • X)) =
          Lf (NormedSpace.exp ((t : ℂ) • -X)) := by
        intro t
        show β ⬝ᵥ ((g * NormedSpace.exp ((t : ℂ) • X))⁻¹ *ᵥ xOne k r z) =
          β ⬝ᵥ (NormedSpace.exp ((t : ℂ) • -X) *ᵥ (g⁻¹ *ᵥ xOne k r z))
        rw [Matrix.mul_inv_rev, smul_neg, Matrix.exp_neg, ← Matrix.mulVec_mulVec]
      rw [rdv_of_linear (cMulD k r z β) g X (-X) Lf hf]
      show β ⬝ᵥ ((-X) *ᵥ (g⁻¹ *ᵥ xOne k r z)) = -((β ᵥ* X) ⬝ᵥ (g⁻¹ *ᵥ xOne k r z))
      rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec]
  · intro y β
    set x1 := xOne k r z
    set C1 : ℝ := (∑ i, ‖(star x1 ᵥ* Hpk k r) i‖) * (∑ j, ‖y j‖)
    set C2 : ℝ := (∑ i, ‖(β ᵥ* Hpk k r) i‖) * (∑ j, ‖(Hpk k r *ᵥ x1) j‖)
    refine ⟨max C1 C2, fun g hg => ?_⟩
    have hg' : gᴴ * Hpk k r * g = Hpk k r := hg
    have hS : 0 ≤ ∑ i, ∑ j, ‖g i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    refine ⟨?_, ?_⟩
    · have e : cMul k r z y g = (star x1 ᵥ* Hpk k r) ⬝ᵥ (g *ᵥ y) := by
        show star x1 ⬝ᵥ (Hpk k r *ᵥ (g *ᵥ y)) = _
        rw [Matrix.dotProduct_mulVec]
      rw [e]
      exact (dot_bound _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
    · have e : cMulD k r z β g = (β ᵥ* Hpk k r) ⬝ᵥ (gᴴ *ᵥ (Hpk k r *ᵥ x1)) := by
        show β ⬝ᵥ (g⁻¹ *ᵥ x1) = _
        rw [inv_of_UH hH hg', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
      have hT : ∑ i, ∑ j, ‖gᴴ i j‖ = ∑ i, ∑ j, ‖g i j‖ := by
        simp only [Matrix.conjTranspose_apply, norm_star]
        exact Finset.sum_comm
      rw [e]
      refine (dot_bound _ _ _).trans ?_
      rw [hT]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hS
end ReciprocityTheory.ChartRestriction.DS.Lap
