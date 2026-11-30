-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Model.euclid_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:55:29.296885+00:00
-- url     : https://prove2.me/submissions/75c63c4c-7f5a-4152-864c-71ae87a63079

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Theorems.hex_4e.hex_c4.Thm_Formalism_L2_SG_Pf_BH_Model_norm_sq_euclid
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
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Model
namespace Formalism.L2.SG.Pf.BH.Model
theorem _root_.solution (a b : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : EuclideanSpace ℝ (Fin a), ∫⁻ y : EuclideanSpace ℝ (Fin b), F (‖x‖ ^ 2 + ‖y‖ ^ 2) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (a + b)), F (‖z‖ ^ 2) := by

  have hA := PiLp.volume_preserving_ofLp (Fin a)
  have hB := PiLp.volume_preserving_ofLp (Fin b)
  have hC := PiLp.volume_preserving_ofLp (Fin (a + b))
  have hEa : MeasurableEmbedding (@WithLp.ofLp 2 (Fin a → ℝ)) := (MeasurableEquiv.toLp 2 (Fin a → ℝ)).symm.measurableEmbedding
  have hEb : MeasurableEmbedding (@WithLp.ofLp 2 (Fin b → ℝ)) := (MeasurableEquiv.toLp 2 (Fin b → ℝ)).symm.measurableEmbedding
  have hEc : MeasurableEmbedding (@WithLp.ofLp 2 (Fin (a + b) → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin (a + b) → ℝ)).symm.measurableEmbedding
  have e1 : ∀ x : EuclideanSpace ℝ (Fin a), ‖x‖ ^ 2 = sqs (WithLp.ofLp x) := norm_sq_euclid
  have e2 : ∀ y : EuclideanSpace ℝ (Fin b), ‖y‖ ^ 2 = sqs (WithLp.ofLp y) := norm_sq_euclid
  have e3 : ∀ z : EuclideanSpace ℝ (Fin (a + b)), ‖z‖ ^ 2 = sqs (WithLp.ofLp z) := norm_sq_euclid
  simp_rw [e1, e2, e3]
  rw [hC.lintegral_comp_emb hEc (fun w => F (sqs w))]
  have inner : ∀ x : EuclideanSpace ℝ (Fin a), ∫⁻ y : EuclideanSpace ℝ (Fin b), F (sqs (WithLp.ofLp x) + sqs (WithLp.ofLp y)) =
      ∫⁻ q : Fin b → ℝ, F (sqs (WithLp.ofLp x) + sqs q) :=
    fun x => hB.lintegral_comp_emb hEb (fun q => F (sqs (WithLp.ofLp x) + sqs q))
  simp_rw [inner]
  rw [hA.lintegral_comp_emb hEa (fun p => ∫⁻ q : Fin b → ℝ, F (sqs p + sqs q))]

  have hS : Measurable fun w : Fin (a + b) → ℝ => sqs w := by unfold sqs; fun_prop
  have hsum := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)
  have hcong := volume_measurePreserving_piCongrLeft (fun _ : Fin (a + b) => ℝ) finSumFinEquiv
  rw [← hcong.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ finSumFinEquiv).measurableEmbedding]
  rw [← hsum.symm.lintegral_comp_emb (MeasurableEquiv.sumPiEquivProdPi _).symm.measurableEmbedding]
  rw [Measure.volume_eq_prod, lintegral_prod _ ?meas]
  · refine lintegral_congr fun p => lintegral_congr fun q => ?_
    congr 1
    symm
    unfold sqs
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have h1 : ∀ (g : Fin a ⊕ Fin b → ℝ) (i : Fin a),
        (Equiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv) g (Fin.castAdd b i) = g (Sum.inl i) := fun g i => by
      rw [← finSumFinEquiv_apply_left, Equiv.piCongrLeft_apply_apply]
    have h2 : ∀ (g : Fin a ⊕ Fin b → ℝ) (i : Fin b),
        (Equiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv) g (Fin.natAdd a i) = g (Sum.inr i) := fun g i => by
      rw [← finSumFinEquiv_apply_right, Equiv.piCongrLeft_apply_apply]
    simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, h1, h2, Equiv.sumPiEquivProdPi]
  · exact ((hF.comp hS).comp (MeasurableEquiv.piCongrLeft _ finSumFinEquiv).measurable).comp
      (MeasurableEquiv.sumPiEquivProdPi _).symm.measurable |>.aemeasurable
end Formalism.L2.SG.Pf.BH.Model
