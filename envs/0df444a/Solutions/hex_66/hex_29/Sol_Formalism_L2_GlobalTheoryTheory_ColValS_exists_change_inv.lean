-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.exists_change_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:09.627047+00:00
-- url     : https://prove2.me/submissions/6e6a6fd0-341e-47e5-a19f-a13faac7ff12

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Theorems.hex_46.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_exists_change
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bf.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_succ_succ
import Theorems.hex_61.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_succ_zero
import Theorems.hex_f2.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_zero_succ
import Theorems.hex_82.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_zero_zero
import Theorems.hex_4b.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colS_apply
import Theorems.hex_eb.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_rowS_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_zero_eq_succ_iff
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
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_succ
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_zero
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_zero_succ
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_zero_zero
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.colS_apply
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.rowS_apply
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.zero_eq_succ_iff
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) (w : Pl.Pl) {n : ℕ}
  (Q : HLat LL) (e : Q.ι ≃ Fin n)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (γ γ' : Matrix (Fin n) (Fin n) LL) (h : LocBasisG Pl w Q e γ)
    (h' : LocBasisG Pl w Q e γ') :
    ∃ k : Matrix (Fin n) (Fin n) (intW Pl w), IsUnit k.det ∧ γ'⁻¹ = k.map (intW Pl w).subtype * γ⁻¹ := by
  obtain ⟨k, hk⟩ := exists_change Pl w Q e γ γ' h h'
  obtain ⟨k2, hk2⟩ := exists_change Pl w Q e γ' γ h' h
  have hkk : k2 * k = 1 := by
    have h1 : γ * ((k2 * k).map (intW Pl w).subtype) = γ * 1 := by
      rw [Matrix.map_mul, ← Matrix.mul_assoc, ← hk2, ← hk, Matrix.mul_one]
    have h2 := congrArg (fun M => γ⁻¹ * M) h1
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h.1, Matrix.one_mul] at h2
    apply Matrix.map_injective Subtype.val_injective
    exact h2.trans (Matrix.map_one _ rfl rfl).symm
  refine ⟨k, IsUnit.of_mul_eq_one k2.det ?_, ?_⟩
  · rw [mul_comm, ← Matrix.det_mul, hkk, Matrix.det_one]
  · calc γ'⁻¹ = γ'⁻¹ * (γ * γ⁻¹) := by rw [Matrix.mul_nonsing_inv _ h.1, Matrix.mul_one]
      _ = γ'⁻¹ * (γ' * k.map (intW Pl w).subtype) * γ⁻¹ := by rw [← hk, Matrix.mul_assoc]
      _ = k.map (intW Pl w).subtype * γ⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h'.1, Matrix.one_mul]
end Formalism.L2.GlobalTheoryTheory.ColValS
