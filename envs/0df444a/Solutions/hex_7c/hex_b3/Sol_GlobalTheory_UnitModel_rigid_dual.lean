-- Prove2me | solution 1 for GlobalTheory.UnitModel.rigid_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:34:41.40089+00:00
-- url     : https://prove2.me/submissions/2d5650a7-240b-4ae3-bff7-3df152ebb58b

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_d9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelationGradient
import Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstOrderRigid
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyNumeratorCoeffNormLeOne
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_6b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointsDistinctModMaximalIdeal
import Definitions.hex_ee.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexMapMulLeftLatticeOfSqEqNeg
import Definitions.hex_e9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulSqrtNegOddPolynomialIdentity
import Definitions.hex_cd.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointTransportEmbedding
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UnitModel_coeff_fstP
import Theorems.hex_11.hex_14.Thm_GlobalTheory_UnitModel_coeff_sndP
import Theorems.hex_93.hex_df.Thm_GlobalTheory_UnitModel_sndP_add
import Theorems.hex_e1.hex_18.Thm_GlobalTheory_UnitModel_sndP_sub
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_UnitModel_sndP_mul
import Theorems.hex_ac.hex_78.Thm_GlobalTheory_UnitModel_sndP_C
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_UnitModel_sndP_X
import Theorems.hex_f2.hex_85.Thm_GlobalTheory_UnitModel_sndP_derivative
import Theorems.hex_94.hex_ed.Thm_GlobalTheory_UnitModel_sndP_two
import Theorems.hex_62.hex_09.Thm_GlobalTheory_UnitModel_fstP_add
import Theorems.hex_88.hex_fe.Thm_GlobalTheory_UnitModel_fstP_sub
import Theorems.hex_50.hex_f7.Thm_GlobalTheory_UnitModel_fstP_mul
import Theorems.hex_7e.hex_32.Thm_GlobalTheory_UnitModel_fstP_pow
import Theorems.hex_06.hex_84.Thm_GlobalTheory_UnitModel_fstP_C
import Theorems.hex_27.hex_62.Thm_GlobalTheory_UnitModel_fstP_X
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_UnitModel_fstP_two
import Theorems.hex_df.hex_88.Thm_GlobalTheory_UnitModel_fstP_derivative
import Theorems.hex_02.hex_04.Thm_GlobalTheory_UnitModel_sndP_pow
import Theorems.hex_87.hex_21.Thm_GlobalTheory_UnitModel_degree_sndP_lt
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_6e.Thm_GlobalTheory_TangentRigid_first_order_rigid
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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


attribute [local simp] GlobalTheory.UnitModel.coeff_fstP
attribute [local simp] GlobalTheory.UnitModel.coeff_sndP

set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum Polynomial
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitModel
variable {k : Type} [Field k]
namespace GlobalTheory.UnitModel
theorem _root_.solution (m : ℕ) (A B a : DualNumber k) (n h : (DualNumber k)[X]) (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (ha : a.snd = 0) (ha0 : a.fst ≠ 0) (hsq : a ^ 2 = -(2 * (m : DualNumber k) + 1))
    (hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 1) (hn : n.Monic) (hh : h.Monic) (dn : n.natDegree = 2 * m + 1)
    (dh : h.natDegree = m) (hc : IsCoprime (fstP n) (fstP h))
    (e : (X ^ 3 + C A * X + C B) * (derivative n * h - 2 * n * derivative h) ^ 2 =
      n ^ 3 + C (a ^ 4 * A) * n * h ^ 4 + C (a ^ 6 * B) * h ^ 6) :
    A.snd = 0 ∧ B.snd = 0 ∧ sndP n = 0 ∧ sndP h = 0 := by
  have e1 := congrArg fstP e
  have e2 := congrArg sndP e
  simp only [fstP_add, fstP_sub, fstP_mul, fstP_pow, fstP_C, fstP_X, fstP_two, fstP_derivative,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow] at e1
  have p2 := fun f : (DualNumber k)[X] => sndP_pow f 1
  have p3 := fun f : (DualNumber k)[X] => sndP_pow f 2
  have p4 := fun f : (DualNumber k)[X] => sndP_pow f 3
  have p6 := fun f : (DualNumber k)[X] => sndP_pow f 5
  have s4 : (a ^ 4 * A).snd = a.fst ^ 4 * A.snd := by simp [TrivSqZeroExt.snd_pow, ha]
  have s6 : (a ^ 6 * B).snd = a.fst ^ 6 * B.snd := by simp [TrivSqZeroExt.snd_pow, ha]
  simp only [Nat.reduceAdd] at p2 p3 p4 p6
  simp only [p2, p3, p4, p6, sndP_add, sndP_sub, sndP_mul, sndP_C, sndP_X, sndP_two, sndP_derivative, s4, s6,
    fstP_add, fstP_sub, fstP_mul, fstP_pow, fstP_C, fstP_X, fstP_two, fstP_derivative,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow] at e2
  have f1 := congrArg (TrivSqZeroExt.fstHom k k k) hΔ
  have f2 := congrArg (TrivSqZeroExt.fstHom k k k) hsq
  simp only [map_mul, map_add, map_pow, map_neg, map_ofNat, map_one, map_natCast, TrivSqZeroExt.fstHom_apply] at f1 f2
  have f3 : -16 * (12 * A.fst ^ 2 * A.snd + 54 * B.fst * B.snd) = 0 := by
    have t : ∀ j : ℕ, ((j : DualNumber k)).snd = 0 ∧ ((j : DualNumber k)).fst = j := fun j => by simp
    have g := congrArg TrivSqZeroExt.snd hΔ
    have t4 := t 4
    have t16 := t 16
    have t27 := t 27
    simp only [Nat.cast_ofNat] at t4 t16 t27
    rw [show A ^ 3 = A * A * A by ring, sq] at g
    simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_neg,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_one, t4, t16, t27] at g
    linear_combination g
  have h16 : (-16 : k) ≠ 0 := by
    rw [show (-16 : k) = -(2 ^ 4) by norm_num]
    exact neg_ne_zero.2 (pow_ne_zero _ h2)
  refine GlobalTheory.TangentRigid.first_order_rigid k m A.fst B.fst a.fst A.snd B.snd (fstP n) (fstP h) (sndP n) (sndP h) h2 h3 ha0 f2
    (fun h0 => by rw [h0] at f1; simp at f1) ((mul_eq_zero.1 f3).resolve_left h16) (hn.map _) (hh.map _)
    ((hn.natDegree_map _).trans dn) ((hh.natDegree_map _).trans dh) (dn ▸ degree_sndP_lt hn)
    (dh ▸ degree_sndP_lt hh) hc e1 ?_
  push_cast at e2
  linear_combination e2
end GlobalTheory.UnitModel
