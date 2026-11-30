-- Prove2me | solution 1 for GlobalTheory.Amp.Rad.pEl_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:34:42.008371+00:00
-- url     : https://prove2.me/submissions/5cf92129-a1f8-48c3-ae5a-8e9e54a8a3e7

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_Amp_Rad_sum3
import Theorems.hex_9b.hex_cc.Thm_GlobalTheory_Amp_Rad_star_sg
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_Amp_Rad_herm_Hb
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_Amp_Rad_H_ee
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_Amp_Rad_H_ew
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_Amp_Rad_H_es
import Theorems.hex_47.hex_00.Thm_GlobalTheory_Amp_Rad_H_we
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_Amp_Rad_H_ww
import Theorems.hex_49.hex_29.Thm_GlobalTheory_Amp_Rad_H_ws
import Theorems.hex_f8.hex_9e.Thm_GlobalTheory_Amp_Rad_H_se
import Theorems.hex_2b.hex_23.Thm_GlobalTheory_Amp_Rad_H_sw
import Theorems.hex_02.hex_79.Thm_GlobalTheory_Amp_Rad_H_ss
import Theorems.hex_44.hex_7b.Thm_GlobalTheory_Amp_Rad_herm_star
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}
namespace GlobalTheory.Amp.Rad
theorem _root_.solution (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (hS : Sᴴ = -S) :
    pEl k r B S ∈ UH (Hpk k r) := by
  show _ = _
  ext x y
  simp only [Matrix.mul_apply, sum3, Matrix.conjTranspose_apply]
  induction x using cases3 <;> induction y using cases3 <;>
    simp [pEl_ee, pEl_ew, pEl_es, pEl_we, pEl_ww, pEl_ws, pEl_se, pEl_sw, pEl_ss,
      H_ee, H_ew, H_es, H_we, H_ww, H_ws, H_se, H_sw, H_ss, apply_ite (starRingEnd ℂ)]
  · simp only [eq_comm]
  · rename_i i j
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · rename_i j b
    have : (starRingEnd ℂ) (sg k j) = sg k j := star_sg j
    rw [this]; ring
  · simp only [eq_comm]
  · rename_i a b
    have h1 : herm (Hb k) (B b) (B a) = ∑ j, (starRingEnd ℂ) (B a j) * sg k j * B b j := by
      rw [herm_Hb]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]
    have h2 : (starRingEnd ℂ) (herm (Hb k) (B a) (B b)) = herm (Hb k) (B b) (B a) := herm_star _ _
    have h3 : (starRingEnd ℂ) (S b a) = -S a b := congrFun (congrFun hS a) b
    rw [← h1, h2, h3]; ring
end GlobalTheory.Amp.Rad
