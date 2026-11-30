-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bg_gain_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:13.541844+00:00
-- url     : https://prove2.me/submissions/86abc4ca-2c32-4053-bc11-5f860d925a57

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) (VV' : Finset (HH D))
    (hV : VV' ⊆ VV X K a b p) :
    ∑ j ∈ SizeData₂.lifts D, gainP X K a b p j ≤
      (∑ j ∈ SizeData₂.lifts D,
        ((∑ t0 ∈ VV', max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0)) +
          (∑ t0 ∈ VV X K a b p \ VV', max (g0 X K a b p j t0) 0) +
          ∑ t0 ∈ reps X p \ VV X K a b p, max (g0 X K a b p j t0) 0)) +
      ((∑ t0 ∈ VV X K a b p \ VV', ⌈Sv X K a b p t0⌉.toNat : ℕ) : ℝ) := by
  classical
  set W := VV X K a b p with hW
  have hS : ∀ t0, ∑ j ∈ SizeData₂.lifts D, max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) ≤
      (∑ j ∈ SizeData₂.lifts D, max (g0 X K a b p j t0) 0) + (⌈Sv X K a b p t0⌉.toNat : ℝ) := by
    intro t0
    have h1 : (∑ j ∈ SizeData₂.lifts D, max 0 (gU X K a b p j t0 - Pr X K b p j t0 - max (g0 X K a b p j t0) 0)) ≤
        (⌈Sv X K a b p t0⌉.toNat : ℝ) := by
      unfold Sv
      rw [Int.ceil_intCast]
      refine le_trans (Int.le_ceil _) ?_
      exact_mod_cast Int.self_le_toNat _
    suffices h3 : ∑ j ∈ SizeData₂.lifts D, max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) ≤
        (∑ j ∈ SizeData₂.lifts D, max (g0 X K a b p j t0) 0) +
        ∑ j ∈ SizeData₂.lifts D, max 0 (gU X K a b p j t0 - Pr X K b p j t0 - max (g0 X K a b p j t0) 0) by linarith
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) with h | h
    · rw [max_eq_right h]
      have := le_max_left 0 (gU X K a b p j t0 - Pr X K b p j t0 - max (g0 X K a b p j t0) 0)
      linarith
    · rw [max_eq_left h]
      have := le_max_right 0 (gU X K a b p j t0 - Pr X K b p j t0 - max (g0 X K a b p j t0) 0)
      linarith
  have hnn : ∀ j t0, 0 ≤ max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) :=
    fun j t0 => le_max_of_le_right (le_max_right _ _)
  have hnn0 : ∀ j t0, 0 ≤ max (g0 X K a b p j t0) 0 := fun j t0 => le_max_right _ _

  have hfull : ∑ j ∈ SizeData₂.lifts D,
      ((∑ t0 ∈ W, max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0)) +
        ∑ t0 ∈ reps X p \ W, max (g0 X K a b p j t0) 0) ≤
      (∑ j ∈ SizeData₂.lifts D,
        ((∑ t0 ∈ VV', max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0)) +
          (∑ t0 ∈ W \ VV', max (g0 X K a b p j t0) 0) +
          ∑ t0 ∈ reps X p \ W, max (g0 X K a b p j t0) 0)) +
      ((∑ t0 ∈ W \ VV', ⌈Sv X K a b p t0⌉.toNat : ℕ) : ℝ) := by
    have hsplit : ∀ j, ∑ t0 ∈ W, max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) =
        (∑ t0 ∈ W \ VV', max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0)) +
        ∑ t0 ∈ VV', max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) :=
      fun j => (Finset.sum_sdiff hV).symm
    have hsw : ∑ j ∈ SizeData₂.lifts D, ∑ t0 ∈ W \ VV',
          max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) ≤
        (∑ j ∈ SizeData₂.lifts D, ∑ t0 ∈ W \ VV', max (g0 X K a b p j t0) 0) +
          ((∑ t0 ∈ W \ VV', ⌈Sv X K a b p t0⌉.toNat : ℕ) : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := SizeData₂.lifts D) (t := W \ VV')]
      push_cast
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun t0 _ => hS t0)
    simp only [hsplit, Finset.sum_add_distrib] at hsw ⊢
    linarith
  refine le_trans ?_ hfull
  apply Finset.sum_le_sum
  intro j _
  unfold gainP
  split_ifs
  · exact add_nonneg (Finset.sum_nonneg (fun t0 _ => hnn j t0)) (Finset.sum_nonneg (fun t0 _ => hnn0 j t0))
  · exact le_refl _
end Formalism.MainNotions.G.TopChoiceBounds
