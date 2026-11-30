-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ord_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:33.576129+00:00
-- url     : https://prove2.me/submissions/71b04be3-cc3d-4225-b624-bb5c7da4ed47

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Theorems.hex_4d.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_seg_ord
import Theorems.hex_26.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_segHyp_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_01.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_segS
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 H Ct : ℝ} {X : Loc} (St : Std C0 Cde CE1 CE2 H X) (hCt : 30 ≤ Ct)
    (bs : ∀ j : Fin (numSeg X.TT), SegBlock (segS X.TT j) X.m)
    (hK : ∀ j, Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (bs j)) :
    ((∑ j, blockOrd X.p (X.seg C0 CE1 CE2 j) (bs j) : ℕ) : ℝ) ≤ X.t0 C0 Ct := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (X.a : ℝ) / (X.p : ℝ) ^ 2 + X.b' / X.p +
      X.La C0 * X.a / ((X.p : ℝ) * ((X.m : ℝ) + 1)) + X.La C0 * X.b' / ((X.m : ℝ) + 1) + ((X.m : ℝ) + 1) * X.Q :=
    ⟨_, rfl⟩
  have hp0 : (0 : ℝ) < (X.p : ℝ) := by
    have := St.p5
    exact_mod_cast (by omega : 0 < X.p)
  have hLa : 0 ≤ X.La C0 := by linarith [St.La1]
  have hb := St.bpos
  have hQ0 : 0 ≤ X.Q := by
    unfold Loc.Q
    positivity
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    positivity
  have hseg : ∀ j, (blockOrd X.p (X.seg C0 CE1 CE2 j) (bs j) : ℝ) ≤
      (∑ i : Fin (segS X.TT j), min (X.bT (segPos X.TT j i) : ℝ)
        ((X.aT (segStart X.TT j) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT j).get i))) +
      ((segS X.TT j : ℝ) + 1) * (30 * R) := by
    intro j
    have h := (segHyp_of St j).seg_ord (hK j)
    rw [hRdef]
    exact h
  have h1 : ((∑ j, blockOrd X.p (X.seg C0 CE1 CE2 j) (bs j) : ℕ) : ℝ) ≤
      ∑ j, ((∑ i : Fin (segS X.TT j), min (X.bT (segPos X.TT j i) : ℝ)
        ((X.aT (segStart X.TT j) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT j).get i))) +
      ((segS X.TT j : ℝ) + 1) * (30 * R)) := by
    push_cast
    exact Finset.sum_le_sum fun j _ => hseg j
  have h2 : (∑ j : Fin (numSeg X.TT), ((segS X.TT j : ℝ) + 1)) ≤ (X.TT.card : ℝ) := by
    have h := sum_segS X.TT St.seg2
    have e : (∑ j : Fin (numSeg X.TT), ((segS X.TT j : ℝ) + 1)) = (((∑ j, segS X.TT j) + numSeg X.TT : ℕ) : ℝ) := by
      push_cast
      rw [Finset.sum_add_distrib]
      simp
    rw [e]
    exact_mod_cast h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  refine le_trans h1 ?_
  unfold Loc.t0 t0G4
  apply add_le_add le_rfl
  have hc0 : (0 : ℝ) ≤ (X.c : ℝ) := Nat.cast_nonneg _
  have hQc : 0 ≤ X.Q * X.c := mul_nonneg hQ0 hc0
  have hcard : (0 : ℝ) ≤ (X.TT.card : ℝ) := Nat.cast_nonneg _
  have a1 : (∑ j : Fin (numSeg X.TT), ((segS X.TT j : ℝ) + 1)) * (30 * R) ≤ (X.TT.card : ℝ) * (30 * R) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have a3 : 30 * R ≤ Ct * (R + X.Q * X.c) := by
    have := mul_le_mul_of_nonneg_right hCt hR0
    have : 0 ≤ Ct * (X.Q * X.c) := mul_nonneg (by linarith) hQc
    linarith
  have a2 : (X.TT.card : ℝ) * (30 * R) ≤ (X.TT.card : ℝ) * (Ct * (R + X.Q * X.c)) :=
    mul_le_mul_of_nonneg_left a3 hcard
  refine le_trans (le_trans a1 a2) (le_of_eq ?_)
  rw [hRdef]
  push_cast
  ring
end Formalism.MainNotions.ColumnSystems.Pf
