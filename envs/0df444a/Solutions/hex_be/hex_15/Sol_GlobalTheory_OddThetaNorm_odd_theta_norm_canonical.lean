-- Prove2me | solution 1 for GlobalTheory.OddThetaNorm.odd_theta_norm_canonical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:26:07.532757+00:00
-- url     : https://prove2.me/submissions/3259cde8-6c82-4ee2-aabd-8f71ab9fb1f4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Theorems.hex_f3.hex_59.Thm_GlobalTheory_OddThetaNorm_setAverage_eq_of_fundamental
import Theorems.hex_9d.hex_38.Thm_GlobalTheory_OddThetaNorm_setAverage_fundamentalDomain
import Theorems.hex_84.hex_ba.Thm_GlobalTheory_OddThetaNorm_thetaTranslation_canonicalOddTheta_lattice
import Theorems.hex_14.hex_64.Thm_GlobalTheory_OddThetaNorm_countable_lattice
import Theorems.hex_a5.hex_2d.Thm_GlobalTheory_OddThetaNorm_exists_basis
import Theorems.hex_d7.hex_03.Thm_GlobalTheory_OddThetaNorm_epsilon_fundamental
import Theorems.hex_e3.hex_e8.Thm_GlobalTheory_OddThetaNorm_weight_invariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_LatticeAreaBound_area_eq
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_OddTheta_area_eq
import Theorems.hex_f3.hex_ec.Thm_GlobalTheory_ThetaNorm_integral_norm_sq_thetaChar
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm
variable {Λ : AddSubgroup ℂ} {a : ℂ} {τ : ℍ} (ha : a ≠ 0)
  (h : ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, a * (m * (τ : ℂ) + n) = x)
include ha h
namespace GlobalTheory.OddThetaNorm
theorem _root_.solution : nrm1Sq Λ (canTheta a τ) = (Real.sqrt (2 * τ.im))⁻¹ := by
  haveI := countable_lattice ha h
  obtain ⟨b, h1, h2, hb⟩ := exists_basis ha h
  have key := ThetaNorm.integral_norm_sq_thetaChar 1 !![(τ : ℂ)] ![1 / 2] ![1 / 2]
    (by ext i j; fin_cases i; fin_cases j; rfl)
    (by
      have : (!![(τ : ℂ)]).map Complex.im = Matrix.diagonal fun _ => τ.im := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [this]
      exact Matrix.PosDef.diagonal fun _ => τ.im_pos)
  rw [nrm1Sq]
  refine (setAverage_eq_of_fundamental (epsilon_fundamental ha h) hb
    (f := fun z => ‖canTheta a τ z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2 / area Λ))
    (weight_invariant (thetaTranslation_canonicalOddTheta_lattice ha h))).trans ?_
  rw [setAverage_fundamentalDomain]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
    (key.trans (by simp))
  have e : ∑ i, p i • b i = a * (p (.inl 0) + p (.inr 0) * τ) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, h1, h2, Complex.real_smul]
    ring
  have e2 : (fun i => (((![1 / 2] : Fin 1 → ℝ) i : ℝ) : ℂ)) = ![1 / 2] := by
    ext i; fin_cases i; simp
  have e3 : ((fun i => (p (.inl i) : ℂ)) + (!![(τ : ℂ)]).mulVec fun i => (p (.inr i) : ℂ)) =
      ![(p (.inl 0) : ℂ) + p (.inr 0) * τ] := by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, mul_comm]
  simp only [e, e2, e3, canTheta, mul_div_cancel_left₀ _ ha, oddTheta,
    LatticeAreaBound.area_eq ha h]
  rw [norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add,
    mul_comm]
  congr 2
  have hy := τ.im_ne_zero
  have hn := norm_ne_zero_iff.2 ha
  rw [show (2 * (τ.im : ℂ)) = ((2 * τ.im : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
    norm_mul, mul_pow, Complex.sq_norm (_ + _)]
  simp [Complex.normSq_apply, Matrix.mulVec, dotProduct, sq]
  field_simp
  ring
end GlobalTheory.OddThetaNorm
