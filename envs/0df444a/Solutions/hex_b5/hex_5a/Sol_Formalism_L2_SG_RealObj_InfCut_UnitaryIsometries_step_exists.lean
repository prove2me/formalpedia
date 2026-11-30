-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.step_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:54:25.629195+00:00
-- url     : https://prove2.me/submissions/f1348720-ea8d-4b37-a379-957162bea8dc

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Theorems.hex_fc.hex_81.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_right
import Theorems.hex_37.hex_10.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_neg_right
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_conj
import Theorems.hex_08.hex_c0.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_add_left
import Theorems.hex_b0.hex_af.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_left
import Theorems.hex_6e.hex_be.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_self_conj
import Theorems.hex_51.hex_f7.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_mul
import Theorems.hex_f5.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_apply
import Theorems.hex_2f.hex_cf.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_fix
import Theorems.hex_c2.hex_12.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_isIsom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (x y : Fin n → ℂ) (hxy : hJ ε x x = hJ ε y y) (hx : hJ ε x x ≠ 0) :
    ∃ g, IsIsom ε g ∧ g *ᵥ x = y ∧ ∀ p, hJ ε x p = 0 → hJ ε y p = 0 → g *ᵥ p = p := by
  have hcr : conj (hJ ε x x) = hJ ε x x := hJ_self_conj ε x
  have hxy' : hJ ε x y = conj (hJ ε y x) := hJ_conj ε x y
  have gen : ∀ u : Fin n → ℂ, hJ ε u x ≠ 0 → hJ ε u u = hJ ε u x + conj (hJ ε u x) →
      IsIsom ε (tv ε u (hJ ε u x)⁻¹) ∧ tv ε u (hJ ε u x)⁻¹ *ᵥ x = x - u := by
    intro u hu hH
    refine ⟨tv_isIsom ε u ?_, ?_⟩
    · have hb : conj (hJ ε u x) ≠ 0 := by rwa [map_ne_zero]
      rw [map_inv₀]
      linear_combination (-((hJ ε u x)⁻¹ * (conj (hJ ε u x))⁻¹)) * hH +
        (-(conj (hJ ε u x))⁻¹) * (mul_inv_cancel₀ hu) + (-(hJ ε u x)⁻¹) * (mul_inv_cancel₀ hb)
    · rw [tv_apply, inv_mul_cancel₀ hu, one_smul]
  by_cases hA : hJ ε (x - y) x = 0
  · have hyx : hJ ε y x = hJ ε x x := by
      rw [hJ_sub_left] at hA
      exact (sub_eq_zero.1 hA).symm
    have hu1 : hJ ε (x + y) x ≠ 0 := by
      rw [hJ_add_left, hyx]
      intro h2
      apply hx
      linear_combination h2 / 2
    have hH1 : hJ ε (x + y) (x + y) = hJ ε (x + y) x + conj (hJ ε (x + y) x) := by
      simp only [hJ_add_left, hJ_add_right, map_add]
      linear_combination hxy' - hxy - hcr
    obtain ⟨hI1, hm1⟩ := gen (x + y) hu1 hH1
    have hc0 : hJ ε y y ≠ 0 := by rw [← hxy]; exact hx
    have hcy : conj (hJ ε y y) = hJ ε y y := hJ_self_conj ε y
    have hξ2 : 2 / hJ ε y y + conj (2 / hJ ε y y) = 2 / hJ ε y y * conj (2 / hJ ε y y) * hJ ε y y := by
      rw [map_div₀, map_ofNat, hcy]
      field_simp
      ring
    refine ⟨tv ε y (2 / hJ ε y y) * tv ε (x + y) (hJ ε (x + y) x)⁻¹, isIsom_mul ε (tv_isIsom ε y hξ2) hI1, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, hm1]
      have e1 : x - (x + y) = -y := by abel
      rw [e1, tv_apply, hJ_neg_right]
      have e2 : 2 / hJ ε y y * -hJ ε y y = -2 := by field_simp
      rw [e2, neg_smul, sub_neg_eq_add, two_smul]
      abel
    · intro p hp1 hp2
      rw [← Matrix.mulVec_mulVec, tv_fix ε (x + y) _ (by rw [hJ_add_left, hp1, hp2, add_zero]), tv_fix ε y _ hp2]
  · have hH : hJ ε (x - y) (x - y) = hJ ε (x - y) x + conj (hJ ε (x - y) x) := by
      simp only [hJ_sub_left, hJ_sub_right, map_sub]
      linear_combination -hxy' - hxy - hcr
    obtain ⟨hI, hm⟩ := gen (x - y) hA hH
    refine ⟨tv ε (x - y) (hJ ε (x - y) x)⁻¹, hI, ?_, ?_⟩
    · rw [hm, sub_sub_cancel]
    · intro p hp1 hp2
      apply tv_fix
      rw [hJ_sub_left, hp1, hp2, sub_zero]
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
