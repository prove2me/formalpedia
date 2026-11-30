-- Prove2me | solution 1 for GlobalTheory.HarmCoeff.coeff_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:05:49.444237+00:00
-- url     : https://prove2.me/submissions/4b2a3b9f-ec00-47e9-baaa-ccd34370cd0e

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_1a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSpectralPartsAnticommuteStatement
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLinesStatement
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLeStatement
import Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockLoweringPartEqSubFockOperatorsStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosOfPosMulInnerOnJointEigenvectorsStatement
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
import Definitions.hex_14.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPos
import Theorems.hex_3b.hex_07.Thm_GlobalTheory_HarmCoeff_hasDerivAt_coeff
import Theorems.hex_d4.hex_87.Thm_GlobalTheory_HarmCoeff_odd_coeff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.HarmCoeff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {ι : V →ₗ[ℂ] H} {u : ℝ → V →ₗ[ℂ] H} {A : Module.End ℂ V}
namespace GlobalTheory.HarmCoeff
theorem _root_.solution (h0 : u 0 = ι) (han : ∀ P, AnalyticOnNhd ℝ (fun t => u t P) Set.univ)
    (hder : ∀ P t, HasDerivAt (fun t => u t P) (u t (A P)) t) (s : Finset ℝ)
    (N S K : ℝ → Module.End ℂ V) (hA : A = ∑ ν ∈ s, (ν : ℂ) • N ν)
    (hN : ∀ ν, A * N ν = N ν * A) (hS : ∀ ν, A * S ν - S ν * A = (-2 * ν : ℂ) • K ν)
    (hK : ∀ ν, A * K ν - K ν * A = (-2 * ν : ℂ) • S ν)
    (aN : ∀ ν x y, inner ℂ (ι (N ν x)) (ι y) = -inner ℂ (ι x) (ι (N ν y)))
    (aS : ∀ ν x y, inner ℂ (ι (S ν x)) (ι y) = inner ℂ (ι x) (ι (S ν y)))
    (aK : ∀ ν x y, inner ℂ (ι (K ν x)) (ι y) = inner ℂ (ι x) (ι (K ν y)))
    (P : V) (hP : ∀ ν, N ν P = S ν P) (m : ℝ → ℝ) (hm : ∀ ν, K ν P = (m ν : ℂ) • P) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q, (∀ ν, N ν Q = S ν Q) →
      inner ℂ (ι Q) (u 1 P) = (c : ℂ) * inner ℂ (ι Q) (ι P) := by
  let φ : ℝ → ℝ := fun t => ∑ ν ∈ s, m ν / 2 * Real.log (1 + Real.cosh (2 * ν * t))
  let ψ : ℝ → ℝ := fun t => ∑ ν ∈ s, ν * m ν * (Real.sinh (2 * ν * t) / (1 + Real.cosh (2 * ν * t)))
  have hφ : ∀ t, HasDerivAt φ (ψ t) t := fun t => by
    refine HasDerivAt.fun_sum fun ν _ => ?_
    have hc : (1 + Real.cosh (2 * ν * t)) ≠ 0 := by
      have := Real.cosh_pos (2 * ν * t); positivity
    have := ((((hasDerivAt_id' t).const_mul (2 * ν)).cosh.const_add 1).log hc).const_mul (m ν / 2)
    refine this.congr_deriv ?_
    ring
  refine ⟨Real.exp (φ 0 - φ 1), Real.exp_pos _, fun Q hQ => ?_⟩
  have hg : ∀ t, HasDerivAt (fun t => (Real.exp (φ t) : ℂ) * inner ℂ (ι Q) (u t P)) 0 t := fun t => by
    have h1 := ((hφ t).exp.ofReal_comp).mul (hasDerivAt_coeff hder (ι Q) P t)
    refine h1.congr_deriv ?_
    have e : inner ℂ (ι Q) (u t (A P)) = -(ψ t : ℂ) * inner ℂ (ι Q) (u t P) := by
      conv_lhs => rw [hA]
      simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, inner_sum,
        inner_smul_right, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [odd_coeff h0 han hder (N ν) (S ν) (K ν) ν (hN ν) (hS ν) (hK ν) (aN ν) (aS ν) (aK ν) Q P
        (hQ ν) (hP ν) t, hm, map_smul, inner_smul_right]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [e, Complex.ofReal_mul]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
  simp only [h0] at hc
  rw [Real.exp_sub, Complex.ofReal_div, div_mul_eq_mul_div, ← hc]
  have : ((Real.exp (φ 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  field_simp
end GlobalTheory.HarmCoeff
