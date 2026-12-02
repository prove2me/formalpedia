-- Prove2me | solution 1 for GlobalTheory.ThetaPar.generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:49:41.477493+00:00
-- url     : https://prove2.me/submissions/37ef9723-32b5-4b02-96d0-4ee9092ea078

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodicStatement
import Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormTangentDenominatorEqOneOfUnitDiscrDoubleStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameterStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifferenceStatement
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelTangentLawAtDoubleStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZeroStatement
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOtherHalfPeriodStatement
import Definitions.hex_f8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateLogNormParallelogramLaw
import Theorems.hex_34.hex_2f.Thm_P2M_GlobalTheory_ThetaPar_lamC_mul__73e0f43c5bd4
import Theorems.hex_4d.hex_bb.Thm_P2M_GlobalTheory_ThetaPar_lamC_sub__7c91f2bbea6a
import Theorems.hex_eb.hex_87.Thm_P2M_GlobalTheory_ThetaPar_lamC_pow__d84ca1512763
import Theorems.hex_17.hex_f8.Thm_GlobalTheory_ThetaPar_ctx
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_ThetaPar_tors_laq
import Theorems.hex_b4.hex_b3.Thm_GlobalTheory_ThetaPar_tors_add
import Theorems.hex_23.hex_49.Thm_GlobalTheory_ThetaPar_tors_sub
import Theorems.hex_f7.hex_a3.Thm_GlobalTheory_ThetaPar_cval_ne_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2b.hex_b1.Thm_GlobalTheory_T_U1_add_mul_U1_sub_at_zero_eq_wpF_sub
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_T_norm_sub_abscissa_eq_one_of_unitDiscr_integral_chords
import Theorems.hex_85.hex_2b.Thm_GlobalTheory_T_padicModel_chordLaw_sum_and_difference
import Theorems.hex_61.hex_13.Thm_GlobalTheory_T_padicModel_equation_tangent_at_latticeParameter
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaPar
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p) (hg : GL3Theta.At D cc δ g)
    (hx : ∀ s : ℂ, GL3Theta.Tors1 p g.abelian₂ s → ‖xAt g s‖ ≤ 1) (P Q : ℂ)
    (hP : GL3Theta.Tors1 p g.abelian₂ P) (hQ : GL3Theta.Tors1 p g.abelian₂ Q) (h1 : P + Q ∉ g.abelian₂) (h2 : P - Q ∉ g.abelian₂) :
    logc g (P + Q) + logc g (P - Q) = 2 * logc g P + 2 * logc g Q := by
  obtain ⟨hlat, hg2, hg3, hwp, hc, hu, ha1, ha2, -, -, -, hΔ⟩ := ctx D cc δ g hg
  have hS : GL3Theta.Tors1 p g.abelian₂ (P + Q) := ⟨h1, tors_add hP.2 hQ.2⟩
  have hD : GL3Theta.Tors1 p g.abelian₂ (P - Q) := ⟨h2, tors_sub hP.2 hQ.2⟩
  obtain ⟨wP, dP⟩ := hwp P (tors_laq hP.2) hP.1
  obtain ⟨wQ, dQ⟩ := hwp Q (tors_laq hQ.2) hQ.1
  obtain ⟨eP, -⟩ := GlobalTheory.T.padicModel_equation_tangent_at_latticeParameter g P hlat hg2 hg3 hP.1 wP dP
  obtain ⟨eQ, -⟩ := GlobalTheory.T.padicModel_equation_tangent_at_latticeParameter g Q hlat hg2 hg3 hQ.1 wQ dQ
  obtain ⟨hne, hadd, hsub⟩ := GlobalTheory.T.padicModel_chordLaw_sum_and_difference g P Q hlat hg2 hg3 hP.1 hQ.1 h1 h2 wP dP wQ dQ
  have hne' : xAt g P - xAt g Q ≠ 0 := sub_ne_zero.2 hne
  have hone := GlobalTheory.T.norm_sub_abscissa_eq_one_of_unitDiscr_integral_chords g.W (xAt g P) (yAt g P) (xAt g Q) (yAt g Q) _ _ ha1 ha2 hΔ eP eQ
    (hx P hP) (hx Q hQ) hne (div_mul_cancel₀ _ hne') (div_mul_cancel₀ _ hne')
    (by rw [← hadd]; exact hx _ hS) (by rw [← hsub]; exact hx _ hD)
  have ediff : xAt g P - xAt g Q =
      ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ 2 * (lamC g.lam (wpF g.abelian₂ Q) - lamC g.lam (wpF g.abelian₂ P)) * (-1) := by
    unfold xAt; ring
  have hwone : ‖lamC g.lam (wpF g.abelian₂ Q) - lamC g.lam (wpF g.abelian₂ P)‖ = 1 := by
    rw [ediff, norm_mul, norm_mul, norm_pow, hu, norm_neg, norm_one] at hone
    simpa using hone
  have key := GlobalTheory.T.U1_add_mul_U1_sub_at_zero_eq_wpF_sub g.abelian₂ hlat P Q hP.1 hQ.1
  have cS := hc _ (tors_laq hS.2)
  have cD := hc _ (tors_laq hD.2)
  have cP := hc _ (tors_laq hP.2)
  have cQ := hc _ (tors_laq hQ.2)
  have key' := congrArg (lamC g.lam) key
  rw [lamC_mul' _ cS cD, lamC_mul' _ (mul_mem (sub_mem wQ wP) (pow_mem cP 2)) (pow_mem cQ 2),
    lamC_mul' _ (sub_mem wQ wP) (pow_mem cP 2), lamC_sub' _ wQ wP, lamC_pow' _ cP, lamC_pow' _ cQ] at key'
  have hn := congrArg norm key'
  simp only [norm_mul, norm_pow, hwone, one_mul] at hn
  change ‖cval g (P + Q)‖ * ‖cval g (P - Q)‖ = ‖cval g P‖ ^ 2 * ‖cval g Q‖ ^ 2 at hn
  have nS := norm_pos_iff.2 (cval_ne_zero hlat h1 cS)
  have nD := norm_pos_iff.2 (cval_ne_zero hlat h2 cD)
  have nP := norm_pos_iff.2 (cval_ne_zero hlat hP.1 cP)
  have nQ := norm_pos_iff.2 (cval_ne_zero hlat hQ.1 cQ)
  have hl := congrArg Real.log hn
  rw [Real.log_mul nS.ne' nD.ne', Real.log_mul (pow_pos nP 2).ne' (pow_pos nQ 2).ne', Real.log_pow,
    Real.log_pow] at hl
  simp only [logc, if_neg h1, if_neg h2, if_neg hP.1, if_neg hQ.1]
  push_cast at hl
  linarith
end GlobalTheory.ThetaPar
