-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.map_muS_cjM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:32.398278+00:00
-- url     : https://prove2.me/submissions/dac5396a-ea86-49d7-a8ce-63b1d274ae68

import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
import Theorems.hex_46.hex_b1.Thm_Formalism_MainNotions_S_Pv_Mom_measurable_cjM
import Theorems.hex_25.hex_ed.Thm_Formalism_MainNotions_S_Pv_Mom_map_haarLie_cjM
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d6.hex_2d.Thm_Formalism_MainNotions_BridgeCSB_continuous_mulP
import Theorems.hex_24.hex_c9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sFinite_haarLie
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8a.hex_8e.Thm_Formalism_MainNotions_S_Pv_Mom_twT_comm_block
import Theorems.hex_c7.hex_11.Thm_Formalism_MainNotions_S_Pv_Mom_twT_inv
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {μW : Measure (Mt k r)} (κN : ENNReal)
    (hW : IsHaarOn (UWset k r z) μW) :
    (muS μW (haarLie (Nset k r) κN)).map (fun x => fun i j => (twT k r * Matrix.of x * (twT k r)⁻¹) i j) =
      muS μW (haarLie (Nset k r) κN) := by
  rw [twT_inv]
  have : SigmaFinite μW := hW.1
  have hsf : SFinite (haarLie (Nset k r) κN) := sFinite_haarLie _ _
  have hmul : Measurable (Formalism.MainNotions.BridgeCSB.mulP (k := k) (r := r)) := Formalism.MainNotions.BridgeCSB.continuous_mulP.measurable
  show ((μW.prod (haarLie (Nset k r) κN)).map Formalism.MainNotions.BridgeCSB.mulP).map cjM =
    (μW.prod (haarLie (Nset k r) κN)).map Formalism.MainNotions.BridgeCSB.mulP
  rw [Measure.map_map measurable_cjM hmul]
  have hae : cjM ∘ Formalism.MainNotions.BridgeCSB.mulP =ᵐ[μW.prod (haarLie (Nset k r) κN)]
      Formalism.MainNotions.BridgeCSB.mulP ∘ Prod.map id cjM := by
    have h0 : (μW.prod (haarLie (Nset k r) κN)) ({x | Matrix.of x ∉ UWset k r z} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hW.2.2.1, zero_mul]
    refine Filter.eventuallyEq_of_mem (s := ({x | Matrix.of x ∉ UWset k r z} ×ˢ Set.univ)ᶜ)
      (measure_eq_zero_iff_ae_notMem.mp h0 |> fun h => by
        rw [Filter.Eventually] at h; simpa [Set.compl_def] using h) ?_
    intro p hp
    have hp1 : Matrix.of p.1 ∈ UWset k r z := by
      by_contra hc
      exact hp ⟨hc, Set.mem_univ _⟩
    have hb := WeylGroupFacts.uw_block hp1
    funext i j
    show (twT k r * Matrix.of (Formalism.MainNotions.BridgeCSB.mulP p) * twTi k r) i j =
      (Matrix.of p.1 * Matrix.of (cjM p.2)) i j
    have e1 : (Matrix.of (Formalism.MainNotions.BridgeCSB.mulP p) : Matrix _ _ ℂ) = Matrix.of p.1 * Matrix.of p.2 := rfl
    have e2 : (Matrix.of (cjM p.2) : Matrix _ _ ℂ) = twT k r * Matrix.of p.2 * twTi k r := rfl
    rw [e1, e2, ← Matrix.mul_assoc, twT_comm_block hb]
    simp only [Matrix.mul_assoc]
  rw [Measure.map_congr hae, ← Measure.map_map hmul (measurable_id.prodMap measurable_cjM)]
  have hmp : MeasurePreserving (Prod.map id cjM) (μW.prod (haarLie (Nset k r) κN)) (μW.prod (haarLie (Nset k r) κN)) :=
    (MeasurePreserving.id μW).prod ⟨measurable_cjM, map_haarLie_cjM κN⟩
  rw [hmp.map_eq]
end Formalism.MainNotions.S.Pv.Mom
