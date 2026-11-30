-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bad_orbit_prob_eq_conditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:38.77482+00:00
-- url     : https://prove2.me/submissions/b5b95ddf-c27d-45b8-8e47-1cb9380e9cf0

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
import Theorems.hex_a1.hex_a9.Thm_Formalism_MainNotions_G_TopChoiceBounds_bernoulli_marginal_sum_eq
import Theorems.hex_f4.hex_db.Thm_Formalism_MainNotions_G_TopChoiceBounds_orbit_positions_map_val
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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Classical
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (δ : ℝ) (h t : HH D) :
    ∃ i₀ < addOrderOf h,
      (∑ T : Finset (HH D), if t ∈ T ∧ J.BadOrb X h t T then UnusedSlot33.bern δ T else 0) =
        δ * Formalism.G0.condProbAt (addOrderOf h) δ i₀ (fun S => ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h) S (L2 D L.sc)
          (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)) := by
  obtain ⟨i, hi⟩ := X.bs_orb h t
  have hi₀ : i % addOrderOf h < addOrderOf h := Nat.mod_lt _ (addOrderOf_pos h)
  refine ⟨i % addOrderOf h, hi₀, ?_⟩
  have ht : X.bs h t + (i % addOrderOf h) • h = t := by rw [mod_addOrderOf_nsmul, hi]
  have hφ : Set.InjOn (fun j : ℕ => X.bs h t + j • h) (range (addOrderOf h) : Set ℕ) := by
    intro a ha b hb e
    have ha' : a < addOrderOf h := by simpa using ha
    have hb' : b < addOrderOf h := by simpa using hb
    exact nsmul_injOn_Iio_addOrderOf ha' hb' (add_left_cancel e)
  have h1 : ∀ T : Finset (HH D), (if t ∈ T ∧ J.BadOrb X h t T then UnusedSlot33.bern δ T else 0) =
      (fun S : Finset ℕ => if i % addOrderOf h ∈ S ∧ ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h) S (L2 D L.sc)
          (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)
          then (1 : ℝ) else 0)
        ((range (addOrderOf h)).filter (fun j => X.bs h t + j • h ∈ T)) * UnusedSlot33.bern δ T := by
    intro T
    have e1 : t ∈ T ↔ i % addOrderOf h ∈ (range (addOrderOf h)).filter (fun j => X.bs h t + j • h ∈ T) := by
      rw [mem_filter, mem_range, ht]
      exact ⟨fun hh => ⟨hi₀, hh⟩, fun hh => hh.2⟩
    have e2 : J.BadOrb X h t T ↔ ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h)
        ((range (addOrderOf h)).filter (fun j => X.bs h t + j • h ∈ T)) (L2 D L.sc)
          (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc) := by
      unfold J.BadOrb IsGoodOrbit
      rw [orbit_positions_map_val]
      rfl
    by_cases hc : t ∈ T ∧ J.BadOrb X h t T
    · rw [if_pos hc]
      have hc' := And.intro (e1.1 hc.1) (e2.1 hc.2)
      simp only [if_pos hc', one_mul]
    · rw [if_neg hc]
      have hc' : ¬ (i % addOrderOf h ∈ (range (addOrderOf h)).filter (fun j => X.bs h t + j • h ∈ T) ∧
          ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h)
            ((range (addOrderOf h)).filter (fun j => X.bs h t + j • h ∈ T)) (L2 D L.sc)
            (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)) :=
        fun hh => hc ⟨e1.2 hh.1, e2.2 hh.2⟩
      simp only [if_neg hc', zero_mul]
  have hm := bernoulli_marginal_sum_eq δ (addOrderOf h) (fun j : ℕ => X.bs h t + j • h) hφ
    (fun S : Finset ℕ => if i % addOrderOf h ∈ S ∧ ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h) S (L2 D L.sc)
          (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)
          then (1 : ℝ) else 0)
  rw [sum_congr rfl (fun T _ => h1 T)]
  refine hm.trans ?_
  unfold Formalism.G0.condProbAt
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases hc : i % addOrderOf h ∈ S ∧ ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf h) S (L2 D L.sc)
          (KG L.sc) (rG L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)
  · simp only [if_pos hc, one_mul]
    have hS : 1 ≤ S.card := card_pos.2 ⟨_, hc.1⟩
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  · simp only [if_neg hc, zero_mul, mul_zero]
end Formalism.MainNotions.G.TopChoiceBounds
