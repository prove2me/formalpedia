-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.gl_action_column_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:05.286327+00:00
-- url     : https://prove2.me/submissions/bc0fe806-3190-4cd7-bd6b-3dd591e65951

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_38.hex_93.Thm_Formalism_MainNotions_LemmaBAlt_exterior_wedge_apply
import Theorems.hex_a2.hex_29.Thm_Formalism_MainNotions_LemmaBAlt_exterior_contraction_apply
import Theorems.hex_33.hex_11.Thm_Formalism_MainNotions_LemmaBAlt_commutator_wedge
import Theorems.hex_67.hex_d1.Thm_Formalism_MainNotions_LemmaBAlt_commutator_contraction
import Theorems.hex_a8.hex_d7.Thm_Formalism_MainNotions_LemmaBAlt_right_wedge_eq_sum
import Theorems.hex_2e.hex_c2.Thm_Formalism_MainNotions_LemmaBAlt_right_contraction_eq_sum
import Theorems.hex_7d.hex_97.Thm_Formalism_MainNotions_LemmaBAlt_derivation_exterior_induction
import Theorems.hex_65.hex_a4.Thm_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul
import Theorems.hex_58.hex_ff.Thm_P2M_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul__01af870e1194
import Theorems.hex_dd.hex_cb.Thm_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_right_smul
import Theorems.hex_3e.hex_40.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_mul
import Theorems.hex_de.hex_da.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_X
import Theorems.hex_21.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_one
import Theorems.hex_ae.hex_a9.Thm_Formalism_MainNotions_LemmaBAlt_linear_map_exterior_wedge
import Theorems.hex_d6.hex_13.Thm_Formalism_MainNotions_LemmaBAlt_linear_map_exterior_contraction
import Theorems.hex_15.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_column_height_mono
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {B : Fin N → ℕ} (Pa : PPath n N LL B) (a b : Fin n) (c : ℤ) (j : ℕ) (J : Finset (Fin n)) :
    glAct R LL Set.univ a b (Kcol R Pa.mu c j J) = columnOperator _ a b c (Kcol R Pa.mu c j) J := by
  induction j generalizing J with
  | zero =>
    have h0 : glAct R LL Set.univ a b (Kcol R Pa.mu c 0 J) = 0 := by
      simp only [Kcol, extOne]
      split_ifs
      · exact gl_action_one LL _ a b
      · exact map_zero _
    rw [h0]
    unfold columnOperator
    split_ifs <;> simp [Kcol, exterior_wedge_apply, exterior_contraction_apply, extOne]
  | succ j ih =>
    simp only [Kcol]
    split_ifs with h
    · have hst := Pa.step ⟨j, h⟩
      set x := letVec (n := n) R (⟨j, h⟩ : Fin N) with hx
      set K := Kcol R Pa.mu c j with hKdef
      have hDx : ∀ m, glAct R LL Set.univ a b (x m) =
          if LL.vec ⟨j, h⟩ then (if m = b then x a else 0) else (if m = a then -x b else 0) := fun m =>
        gl_action_X LL a b _ m
      have hmul := gl_action_mul (R := R) LL Set.univ a b
      by_cases hv : LL.vec ⟨j, h⟩ = true
      · rw [if_pos hv] at hst
        have hle : colH (Pa.mu ⟨j, by omega⟩) c ≤ colH (Pa.mu ⟨j + 1, by omega⟩) c := column_height_mono hst.1 c
        simp only [hv, if_true] at hDx
        unfold colStep
        by_cases hlt : colH (Pa.mu ⟨j, by omega⟩) c < colH (Pa.mu ⟨j + 1, by omega⟩) c
        · rw [if_pos hlt]
          by_cases hc : 1 ≤ c
          · rw [if_pos hc, right_wedge_eq_sum]
            refine derivation_exterior_induction (glAct R LL Set.univ a b).toAddMonoidHom hmul (exteriorWedge _) (linear_map_exterior_wedge _) _ x K ih ?_ J
            simp only [columnOperator, if_pos hc, commutator_wedge, LinearMap.toAddMonoidHom_coe, hDx]
            rw [sum_ite_eq_left_smul, sum_ite_eq_right_smul]
          · rw [if_neg hc, right_contraction_eq_sum]
            refine derivation_exterior_induction (glAct R LL Set.univ a b).toAddMonoidHom hmul (exteriorContraction _) (linear_map_exterior_contraction _) _ x K ih ?_ J
            have e : ∀ m, (-(exteriorWedge (MvPolynomial (Fin N × Fin n) R) a * exteriorContraction _ b)) * exteriorContraction _ m -
                exteriorContraction _ m * (-(exteriorWedge _ a * exteriorContraction _ b)) = if m = a then exteriorContraction _ b else 0 := by
              intro m
              have := commutator_contraction (P := MvPolynomial (Fin N × Fin n) R) b a m
              rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, this]
              split_ifs <;> simp
            simp only [columnOperator, if_neg hc, e, LinearMap.toAddMonoidHom_coe, hDx]
            rw [sum_ite_eq_left_smul', sum_ite_eq_right_smul]
        · rw [if_neg hlt, if_neg (by omega)]
          exact ih J
      · rw [if_neg hv] at hst
        have hle : colH (Pa.mu ⟨j + 1, by omega⟩) c ≤ colH (Pa.mu ⟨j, by omega⟩) c := column_height_mono hst.1 c
        have hv' : LL.vec ⟨j, h⟩ = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hDx
        unfold colStep
        rw [if_neg (by omega)]
        by_cases hlt : colH (Pa.mu ⟨j + 1, by omega⟩) c < colH (Pa.mu ⟨j, by omega⟩) c
        · rw [if_pos hlt]
          by_cases hc : 1 ≤ c
          · rw [if_pos hc, right_contraction_eq_sum]
            refine derivation_exterior_induction (glAct R LL Set.univ a b).toAddMonoidHom hmul (exteriorContraction _) (linear_map_exterior_contraction _) _ x K ih ?_ J
            simp only [columnOperator, if_pos hc, commutator_contraction, LinearMap.toAddMonoidHom_coe, hDx]
            rw [sum_ite_eq_left_smul', sum_ite_eq_right_smul]
            simp
          · rw [if_neg hc, right_wedge_eq_sum]
            refine derivation_exterior_induction (glAct R LL Set.univ a b).toAddMonoidHom hmul (exteriorWedge _) (linear_map_exterior_wedge _) _ x K ih ?_ J
            have e : ∀ m, (-(exteriorWedge (MvPolynomial (Fin N × Fin n) R) a * exteriorContraction _ b)) * exteriorWedge _ m -
                exteriorWedge _ m * (-(exteriorWedge _ a * exteriorContraction _ b)) = if b = m then -exteriorWedge _ a else 0 := by
              intro m
              have := commutator_wedge (P := MvPolynomial (Fin N × Fin n) R) b a m
              rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, this]
              split_ifs <;> simp
            simp only [columnOperator, if_neg hc, e, LinearMap.toAddMonoidHom_coe, hDx]
            rw [sum_ite_eq_left_smul, sum_ite_eq_right_smul]
            simp
        · rw [if_neg hlt]
          exact ih J
    · exact ih J
end Formalism.MainNotions.LemmaBAlt
