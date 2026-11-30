-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.entries_norm_le_one_of_fixing_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:55.176136+00:00
-- url     : https://prove2.me/submissions/fbce8f42-efe6-4fba-a80e-568488968e94

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_8c.hex_27.Thm_Formalism_MainNotions_S_Inh_conjugate_form_entry_of_fixed_column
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
theorem _root_.solution (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hA : Aᴴ * Hb k * A = Hb k)
    (hcol : ∀ l, A l (Fin.last k) = if l = Fin.last k then 1 else 0) (d c : Fin (k + 1)) : ‖A d c‖ ≤ 1 := by
  by_cases hc : c = Fin.last k
  · rw [hc, hcol]
    split_ifs <;> simp
  · have hrow : ∀ m, Hb k (Fin.last k) m = if m = Fin.last k then -1 else 0 := by
      intro m
      unfold Hb
      rw [Matrix.diagonal_apply]
      by_cases hm : m = Fin.last k
      · rw [if_pos hm.symm, if_pos rfl, if_pos hm]
      · rw [if_neg (fun h => hm h.symm), if_neg hm]
    have e0 := congrFun (congrFun hA (Fin.last k)) c
    rw [conjugate_form_entry_of_fixed_column A _ _ _ hcol] at e0
    simp only [hrow] at e0
    rw [Finset.sum_eq_single (Fin.last k) (fun b _ hb => by rw [if_neg hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, if_neg hc] at e0
    have hlast : A (Fin.last k) c = 0 := by simpa using e0
    have e1 := congrFun (congrFun hA c) c
    have hsum : (∑ x, (Complex.normSq (A x c) : ℂ)) = 1 := by
      have hcc : Hb k c c = 1 := by
        unfold Hb
        rw [Matrix.diagonal_apply_eq, if_neg hc]
      rw [hcc] at e1
      rw [← e1]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hin : (∑ l, star (A l c) * Hb k l x) = star (A x c) * Hb k x x := by
        rw [Finset.sum_eq_single x (fun b _ hb => by
          unfold Hb
          rw [Matrix.diagonal_apply, if_neg hb, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [hin]
      by_cases hx : x = Fin.last k
      · rw [hx, hlast]; simp
      · have hxx : Hb k x x = 1 := by
          unfold Hb
          rw [Matrix.diagonal_apply_eq, if_neg hx]
        rw [hxx, mul_one, Complex.normSq_eq_conj_mul_self]
        rfl
    have hsumR : (∑ x, Complex.normSq (A x c)) = 1 := by exact_mod_cast hsum
    have hle : Complex.normSq (A d c) ≤ 1 := by
      rw [← hsumR]
      exact Finset.single_le_sum (f := fun x => Complex.normSq (A x c)) (fun x _ => Complex.normSq_nonneg _)
        (Finset.mem_univ d)
    rw [Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg (A d c)]
end Formalism.MainNotions.S.Inh
