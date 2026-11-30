-- Prove2me | solution 1 for PositivityTheory.RgFd.CkM.uEv_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:48:06.652158+00:00
-- url     : https://prove2.me/submissions/0c5696a3-e677-4d3c-a5e2-278433206951

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_36.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkModel
import Theorems.hex_5e.hex_96.Thm_PositivityTheory_RgFd_CkM_uEv_wt
import Theorems.hex_b9.hex_71.Thm_PositivityTheory_RgFd_CkM_not_cone_neg_root
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_8b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_weight_le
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
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd PositivityTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace PositivityTheory.RgFd.CkM
theorem _root_.solution {ε : Fin n → Bool} {m : Fin n → ℤ} (hm : NonnegDom ε m) {a b : Fin n} (hab : a < b) (he : ε a = ε b) :
    dTau ε m (single a b 1) (uEv ε m) = 0 := by
  set T := modelKType ε hm
  let u : T.V := uEv ε m
  have hwt0 : ∀ c, T.dτ (single c c 1) u = (((m c : ℤ) : ℝ) : ℂ) • u := fun c => uEv_wt hm c
  change T.dτ (single a b 1) u = 0
  by_contra hv
  have hR := KType.kRel T
  set μ : Fin n → ℝ := fun i => ((m i : ℤ) : ℝ) + ((Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) : Fin n → ℝ) i) with hμ
  have hab' : a ≠ b := hab.ne
  have hwt : ∀ c, T.dτ (single c c 1) (T.dτ (single a b 1) u) = ((μ c : ℝ) : ℂ) • T.dτ (single a b 1) u := by
    intro c
    have h := congrArg (fun F : Module.End ℂ T.V => F u) (hR c c a b rfl he)
    simp only [kunits, LinearMap.sub_apply, Module.End.mul_apply, ContinuousLinearMap.coe_coe] at h
    rw [hwt0 c, map_smul] at h
    have h' := sub_eq_iff_eq_add.mp h
    refine h'.trans ?_
    by_cases hca : c = a
    · have hcb : c ≠ b := hca ▸ hab'
      rw [if_pos hca, if_neg (Ne.symm hcb)]
      subst hca
      simp only [hμ, Pi.sub_apply, Pi.single_apply, if_true, if_neg hcb, ContinuousLinearMap.coe_coe,
        LinearMap.zero_apply, sub_zero]
      push_cast
      module
    · by_cases hcb : c = b
      · rw [if_neg hca, if_pos hcb.symm]
        subst hcb
        simp only [hμ, Pi.sub_apply, Pi.single_apply, if_true, if_neg hca, ContinuousLinearMap.coe_coe,
          LinearMap.zero_apply, zero_sub]
        push_cast
        module
      · rw [if_neg hca, if_neg (Ne.symm hcb)]
        simp only [hμ, Pi.sub_apply, Pi.single_apply, if_neg hca, if_neg hcb, LinearMap.zero_apply, sub_zero]
        push_cast
        module
  obtain ⟨c, hc, hΛ⟩ := HW.KType.weight_le T hv hwt
  apply not_cone_neg_root hab c (fun a' b' h => (hc a' b' h).1)
  rw [← hΛ]
  funext i
  simp [hμ]
end PositivityTheory.RgFd.CkM
