-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.isCuspOf_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:20.139322+00:00
-- url     : https://prove2.me/submissions/51a681ef-be49-453e-8036-9578af26431c

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_35.hex_84.Thm_GlobalTheory_GLq_GalSer_phi_injective
import Theorems.hex_f7.hex_f4.Thm_GlobalTheory_GLq_GalSer_phi_zero
import Theorems.hex_af.hex_75.Thm_GlobalTheory_GLq_GalSer_mem_rootsBar
import Theorems.hex_14.hex_a9.Thm_GlobalTheory_GLq_GalSer_card_rootsBar
import Theorems.hex_f1.hex_23.Thm_GlobalTheory_GLq_GalSer_exists_minpoly
import Theorems.hex_d2.hex_cd.Thm_GlobalTheory_GLq_GalSer_Rel_symm
import Theorems.hex_54.hex_45.Thm_GlobalTheory_GLq_GalSer_rel_minpoly
import Theorems.hex_d7.hex_86.Thm_GlobalTheory_GLq_GalSer_theta_phi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_d1.Thm_GlobalTheory_Adopt_complexFieldAut_acts_harishChandra_characters
import Theorems.hex_7e.hex_e1.Thm_GlobalTheory_T_complexFieldAut_acts_harishChandra_characters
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) {P : (ZMod g)[X]} {d : ℕ} {χ : Gn g d → ℂ}
    (h : IsCuspOf L P χ) : ∃ P', Rel L τ P P' ∧ IsCuspOf L P' (τ ∘ χ) := by
  obtain ⟨⟨hm, hi, h0, hd⟩, hc, hv⟩ := h
  obtain ⟨x, rfl⟩ := exists_minpoly hm hi
  have hr := rel_minpoly L τ x
  have hint : IsIntegral (ZMod g) (phi L τ x) := Algebra.IsIntegral.isIntegral _
  refine ⟨_, hr, ⟨hr.1, minpoly.irreducible hint, ?_, ?_⟩, (GlobalTheory.T.complexFieldAut_acts_harishChandra_characters g τ).2.2 d χ hc, ?_⟩
  · intro h
    have h2 : (0 : Fbar g) ∈ rootsBar (minpoly (ZMod g) (phi L τ x)) := by
      rw [mem_rootsBar hr.1.ne_zero, ← coeff_zero_eq_aeval_zero', h, map_zero]
    rw [hr.2, Multiset.mem_map] at h2
    obtain ⟨y, hy, hy0⟩ := h2
    have hy1 : y = 0 := phi_injective L τ (hy0.trans (phi_zero L τ).symm)
    rw [hy1, mem_rootsBar hm.ne_zero, ← coeff_zero_eq_aeval_zero'] at hy
    exact h0 ((map_eq_zero _).1 hy)
  · rw [← card_rootsBar, hr.2, Multiset.card_map, card_rootsBar, hd]
  · intro x' hx' y hy z hz
    rw [hr.2, Multiset.mem_map] at hx'
    obtain ⟨w, hw, rfl⟩ := hx'
    rw [Function.comp_apply, hv w hw y hy z hz]
    simp only [theta_phi, map_mul, map_pow, map_neg, map_one, map_sum]
end GlobalTheory.GLq.GalSer
