-- Prove2me | solution 1 for GlobalTheory.LowestTypeDrop.bound_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:38:59.605046+00:00
-- url     : https://prove2.me/submissions/73eeefdc-cf01-48da-a77b-5517ab675e10

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
import Theorems.hex_65.hex_17.Thm_GlobalTheory_LowestTypeDrop_count_three
import Theorems.hex_8b.hex_f7.Thm_GlobalTheory_LowestTypeDrop_countP_le_of_image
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop
namespace GlobalTheory.LowestTypeDrop
theorem _root_.solution (A B C D : List ℚ) (m : ℚ) (hB : B.Nodup) (hBm : ∀ e ∈ B, ∃ k : ℕ, e = -m - k)
    (hA : ∀ e ∈ A, -m < e) (hC : ∀ e ∈ C, -m < e) (x : ℚ) (hx : x ∈ B) :
    x + rl (A ++ B) (C ++ D) x ≤
      -(m + C.length - A.length + ((A.length : ℚ) + B.length - C.length - D.length - 1) / 2) := by
  obtain ⟨N, hN⟩ := hBm x hx
  have hmx : x ≤ -m := by rw [hN]; have : (0 : ℚ) ≤ N := Nat.cast_nonneg N; linarith
  have h1 : B.countP (fun e => decide (x < e)) ≤ N := by
    refine countP_le_of_image B hB _ N (fun k => -m - k) fun e he hlt => ?_
    obtain ⟨k, rfl⟩ := hBm e he
    refine ⟨k, ?_, rfl⟩
    have : -m - N < -m - k := by simpa [hN] using hlt
    exact_mod_cast (show (k : ℚ) < N by linarith)
  have h2 := count_three B x
  have h3 : B.count x ≤ 1 := List.nodup_iff_count_le_one.1 hB x
  have h4 : A.countP (fun e => decide (x < e)) ≤ A.length := List.countP_le_length
  have h5 : C.countP (fun e => decide (x < e)) = C.length :=
    List.countP_eq_length.2 fun e he => by simpa using hmx.trans_lt (hC e he)
  have h6 : C.countP (fun e => decide (e < x)) = 0 :=
    List.countP_eq_zero.2 fun e he => by simpa using (hmx.trans_lt (hC e he)).le
  have h7 : D.countP (fun e => decide (e < x)) ≤ D.length := List.countP_le_length
  unfold rl
  simp only [List.countP_append, h5, h6]
  push_cast
  have h1' : ((B.countP (fun e => decide (x < e)) : ℕ) : ℚ) ≤ N := by exact_mod_cast h1
  have h2' : (B.length : ℚ) ≤ (B.countP (fun e => decide (e < x)) : ℕ) +
      (B.countP (fun e => decide (x < e)) : ℕ) + 1 := by exact_mod_cast (by omega)
  have h4' : ((A.countP (fun e => decide (x < e)) : ℕ) : ℚ) ≤ A.length := by exact_mod_cast h4
  have h7' : ((D.countP (fun e => decide (e < x)) : ℕ) : ℚ) ≤ D.length := by exact_mod_cast h7
  have h8 : (0 : ℚ) ≤ (D.countP (fun e => decide (x < e)) : ℕ) := Nat.cast_nonneg _
  have h9 : (0 : ℚ) ≤ (A.countP (fun e => decide (e < x)) : ℕ) := Nat.cast_nonneg _
  linarith
end GlobalTheory.LowestTypeDrop
