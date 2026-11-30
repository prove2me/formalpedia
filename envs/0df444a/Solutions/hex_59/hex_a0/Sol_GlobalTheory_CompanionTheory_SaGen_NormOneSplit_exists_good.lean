-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NormOneSplit.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:02:52.416201+00:00
-- url     : https://prove2.me/submissions/50089849-4d79-4937-97cb-73bd7457c5eb

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c5.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NormOneSplit
open Polynomial
namespace GlobalTheory.CompanionTheory.SaGen.NormOneSplit
theorem _root_.solution {K : Type} [Field K] [CharZero K] (a p q : K) (ha : a ≠ 0) :
    ∃ m : K, m ≠ 0 ∧ a - m * p ≠ 0 ∧ a - m⁻¹ * q ≠ 0 ∧ 2 * a - m * p - m⁻¹ * q ≠ 0 := by
  set P1 : K[X] := C a - C p * X with hP1
  set P2 : K[X] := C a * X - C q with hP2
  set P3 : K[X] := C (2 * a) * X - C p * X ^ 2 - C q with hP3
  have h1 : P1 ≠ 0 := by
    intro h
    have := congrArg (fun f => Polynomial.coeff f 0) h
    simp [hP1] at this
    exact ha this
  have h2 : P2 ≠ 0 := by
    intro h
    have := congrArg (fun f => Polynomial.coeff f 1) h
    simp [hP2, Polynomial.coeff_X, Polynomial.coeff_C] at this
    exact ha this
  have h3 : P3 ≠ 0 := by
    intro h
    have := congrArg (fun f => Polynomial.coeff f 1) h
    simp [hP3, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at this
    exact ha this
  have hP : (X * P1 * P2 * P3 : K[X]) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero h1) h2) h3
  have hex : ∃ m : K, (X * P1 * P2 * P3 : K[X]).eval m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP (Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_univ.mono fun m _ => hcon m))
  obtain ⟨m, hm⟩ := hex
  simp only [eval_mul, eval_X] at hm
  have hm0 : m ≠ 0 := fun h => hm (by simp [h])
  have e1 : a - m * p ≠ 0 := by
    intro h
    apply hm
    have : eval m P1 = 0 := by simp [hP1]; linear_combination h
    simp [this]
  have e2 : a * m - q ≠ 0 := by
    intro h
    apply hm
    have : eval m P2 = 0 := by simp [hP2]; linear_combination h
    simp [this]
  have e3 : 2 * a * m - p * m ^ 2 - q ≠ 0 := by
    intro h
    apply hm
    have : eval m P3 = 0 := by simp [hP3]; linear_combination h
    simp [this]
  refine ⟨m, hm0, e1, ?_, ?_⟩
  · intro h
    apply e2
    have : a * m - q = m * (a - m⁻¹ * q) := by field_simp
    rw [this, h, mul_zero]
  · intro h
    apply e3
    have : 2 * a * m - p * m ^ 2 - q = m * (2 * a - m * p - m⁻¹ * q) := by field_simp
    rw [this, h, mul_zero]
end GlobalTheory.CompanionTheory.SaGen.NormOneSplit
