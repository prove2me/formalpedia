-- Prove2me | solution 2 for Formalism.L2.G.Model.mem_nablaLTw_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:51:52.681997+00:00
-- url     : https://prove2.me/submissions/e564dfca-698f-46f8-bb24-213e1f77ed68

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_18.hex_d9.Thm_Formalism_L2_G_Model_Aa_inv_mul
import Theorems.hex_11.hex_74.Thm_Formalism_L2_G_Model_fl_rowAct_one
import Theorems.hex_fc.hex_f4.Thm_Formalism_L2_G_Model_twist_theta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_68.Thm_Formalism_GradedWeylDivisibility_nablaLTwMem
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bd.hex_ea.Thm_Formalism_L2_G_Model_lin_Hd
import Theorems.hex_ad.hex_71.Thm_Formalism_L2_G_Model_lin_comp__ad7196
import Theorems.hex_ec.hex_9e.Thm_Formalism_L2_G_Model_lin_one__ec9ef7
import Theorems.hex_d6.hex_04.Thm_Formalism_L2_G_Model_map_Hd
import Theorems.hex_90.hex_19.Thm_Formalism_L2_G_Model_map_theta
import Theorems.hex_c4.hex_c5.Thm_Formalism_L2_G_Model_nuOf_letterWt
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (d : ℕ) (vec : Bool) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det)
    (x : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    x ∈ nablaLTw O Kf m (letterWt m d vec) g ↔
      ∃ P ∈ Hd O (m + 1) d, x = theta Kf m vec (lin (Aa vec g⁻¹) (map (algebraMap O Kf) P)) := by
  have hgi : IsUnit (g⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hg.ringInverse
  have hν : (fun t => (letterWt m d vec t - letterWt m d vec (Fin.last m)).toNat) = nuL m d vec :=
    nuOf_letterWt m hm d vec
  rw [nablaLTwMem O Kf m _ g hg, hν, ← theta_Hd O m hm d vec]
  set e : ℤ := letterWt m d vec (Fin.last m) with he
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
    refine ⟨P, hP, ?_⟩
    have hx' : map (algebraMap O Kf) (theta O m vec P) = g.det ^ e • rowAct Kf g x := hx
    rw [map_theta] at hx'
    rw [← twist_theta Kf m hm d vec g⁻¹ hgi _ (map_Hd _ P hP), hx', map_smul, smul_smul, ← he]
    have h1 : rowAct Kf g⁻¹ (rowAct Kf g x) = x := by
      have := congrArg (fun f => f x) (rowActMul Kf (m + 1) (m + 1) g⁻¹ g)
      simp only [AlgHom.comp_apply] at this
      rw [this, Matrix.mul_nonsing_inv g hg, fl_rowAct_one]
    rw [h1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hg.ne_zero),
      one_smul]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨theta O m vec P, ⟨P, hP, rfl⟩, ?_⟩
    show map (algebraMap O Kf) (theta O m vec P) = _
    rw [he, twist_theta Kf m hm d vec g hg _ (lin_Hd _ _ (map_Hd _ P hP)), lin_comp, Aa_inv_mul vec g hg, lin_one,
      map_theta]
end Formalism.L2.G.Model
