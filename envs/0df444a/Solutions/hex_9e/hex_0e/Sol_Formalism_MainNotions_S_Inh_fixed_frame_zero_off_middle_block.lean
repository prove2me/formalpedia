-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.fixed_frame_zero_off_middle_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:28.652922+00:00
-- url     : https://prove2.me/submissions/18bd0925-0085-4acf-bd06-de22d07dd413

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_ca.hex_79.Thm_Formalism_MainNotions_S_Inh_outside_middle_block_index
import Theorems.hex_ca.hex_4d.Thm_Formalism_MainNotions_S_Inh_hermitian_form_dual_basis_row
import Theorems.hex_9a.hex_ea.Thm_Formalism_MainNotions_S_Inh_hermitian_form_basis_row
import Theorems.hex_8c.hex_27.Thm_Formalism_MainNotions_S_Inh_conjugate_form_entry_of_fixed_column
import Theorems.hex_a9.hex_8f.Thm_Formalism_MainNotions_S_Inh_column_eq_basis_of_fixes_vector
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k r : ℕ)
variable {k r}
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hU : g ∈ UH (Hpk k r))
    (hfix : ∀ a : Fin r, g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g *ᵥ bvec (esI k r a) = bvec (esI k r a))
    (m : Fin (2 * r + k + 1)) (hm : m ∉ Set.range (wI k r)) (j : Fin (k + 1)) : g m (wI k r j) = 0 := by
  have hU' : gᴴ * Hpk k r * g = Hpk k r := hU
  have hj := j.2
  rcases outside_middle_block_index k r m hm with h | h
  ·
    have e := congrFun (congrFun hU' (esI k r ⟨m.val, h⟩)) (wI k r j)
    rw [conjugate_form_entry_of_fixed_column g _ _ _ (column_eq_basis_of_fixes_vector g _ (hfix ⟨m.val, h⟩).2)] at e
    simp only [hermitian_form_dual_basis_row] at e
    rw [if_neg (by simp only [wI, eI, Fin.ext_iff]; omega)] at e
    have hme : eI k r ⟨m.val, h⟩ = m := Fin.ext rfl
    rw [hme, Finset.sum_eq_single m (fun b _ hb => by rw [if_neg hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul] at e
    exact e
  · have hm2 := m.2
    have ha : 2 * r + k - m.val < r := by omega
    have e := congrFun (congrFun hU' (eI k r ⟨2 * r + k - m.val, ha⟩)) (wI k r j)
    rw [conjugate_form_entry_of_fixed_column g _ _ _ (column_eq_basis_of_fixes_vector g _ (hfix ⟨2 * r + k - m.val, ha⟩).1)] at e
    simp only [hermitian_form_basis_row] at e
    rw [if_neg (by simp only [wI, esI, Fin.ext_iff]; omega)] at e
    have hme : esI k r ⟨2 * r + k - m.val, ha⟩ = m := Fin.ext (by simp only [esI]; omega)
    rw [hme, Finset.sum_eq_single m (fun b _ hb => by rw [if_neg hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul] at e
    exact e
end Formalism.MainNotions.S.Inh
