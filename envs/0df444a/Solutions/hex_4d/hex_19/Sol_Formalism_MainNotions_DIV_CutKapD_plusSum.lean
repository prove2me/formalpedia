-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutKapD.plusSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:20.864277+00:00
-- url     : https://prove2.me/submissions/4eac84cd-5820-48e8-bdb5-5597ba6be339

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemmaBridge
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Theorems.hex_a7.hex_76.Thm_Formalism_MainNotions_DIV_CutKapD_aff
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutKapD
open Finset ConditionalKappaBounds.KapD
namespace Formalism.MainNotions.DIV.CutKapD
theorem _root_.solution (k m t j : ℕ) (hk : 1 ≤ k) (hj : j ≤ m) (v : Fin (k - 1) → ℚ) (b : Fin m → ℚ) (e : ℚ) :
    ∑ i : Fin (k + j - 1), aPlusC k m t j v b e i =
      (∑ i : Fin (k - 1), v i) - (∑ x ∈ range j, bbF m b x) +
        ((k + j - 1 : ℕ) : ℚ) * e - ((k + j - 1 : ℕ) : ℚ) * (((k + j - 1 : ℕ) : ℚ) + t) / 2 := by
  have hs : ∀ i : ℕ, aPlusC k m t j v b e i = sigParC k m v b i +
      (e - (((k + m - 1 + t : ℕ) : ℚ) - 1 - 2 * (i : ℚ)) / 2 - (((k : ℚ) + j - 1) - ((m : ℚ) - j)) / 2) := by
    intro i; unfold aPlusC; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => aPlusC k m t j v b e i) (k + j - 1)]
  rw [sum_congr rfl (fun i _ => hs i), sum_add_distrib, aff]
  have e1 : k + j - 1 = (k - 1) + j := by omega
  rw [e1, sum_range_add]
  have h1 : ∑ i ∈ range (k - 1), sigParC k m v b i = ∑ i : Fin (k - 1), v i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => sigParC k m v b i)]
    refine sum_congr rfl fun i _ => ?_
    simp [sigParC, i.2]
  have h2 : ∑ x ∈ range j, sigParC k m v b (k - 1 + x) = -∑ x ∈ range j, bbF m b x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x < m := lt_of_lt_of_le (mem_range.mp hx) hj
    simp [sigParC, bbF, hx']
  rw [h1, h2]
  have c1 : ((k + m - 1 + t : ℕ) : ℚ) = (k : ℚ) + m - 1 + t := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((k - 1 + j : ℕ) : ℚ) = (k : ℚ) - 1 + j := by
    rw [Nat.cast_add, Nat.cast_sub hk]; push_cast; ring
  rw [c1, c2]
  ring
end Formalism.MainNotions.DIV.CutKapD
