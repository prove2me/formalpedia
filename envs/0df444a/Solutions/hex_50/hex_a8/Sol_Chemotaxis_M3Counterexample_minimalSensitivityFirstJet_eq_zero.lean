-- Prove2me | solution 1 for Chemotaxis.M3Counterexample.minimalSensitivityFirstJet_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:59:56.959082+00:00
-- url     : https://prove2.me/submissions/fa66ef9b-59d7-430e-af39-12d0b379facc

import Definitions.hex_64.hex_50.Def_Chemotaxis_Paper3_MinimalSteadyWADirection
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
theorem blownResidual_base :
    blownResidual blownBase = 0 := by
  rw [blownResidual, blownProfile_base]
  change
    firstModeMeanZero 2 -
        branchSensitivityCLM blownBase •
          inverseDerivativeCLM (blownFlux blownBase) =
      0
  have hflux :
      blownFlux blownBase =
        (1 / 2 : ℝ) •
          branchDerivResolverCLM (firstModeMeanZero 2) := by
    rw [blownFlux_eq_raw]
    apply Subtype.ext
    rw [blownRawFluxOddImag_coe]
    change
      blownMobility blownBase *
          (branchDerivResolverCLM (blownProfile blownBase)).1 =
        (((1 / 2 : ℝ) : ℂ) •
          (branchDerivResolverCLM (firstModeMeanZero 2)).1)
    rw [blownMobility, blownPopulation_base, one_pow,
      blownDenominator_base, ringInverse_two_smul_one, one_mul,
      blownProfile_base]
    change
      (((1 / 2 : ℝ) : ℂ) • (1 : WA 2)) *
          (branchDerivResolverCLM (firstModeMeanZero 2)).1 =
        (((1 / 2 : ℝ) : ℂ) •
          (branchDerivResolverCLM (firstModeMeanZero 2)).1)
    rw [smul_mul_assoc, one_mul]
  rw [hflux, map_smul, inverseDerivative_firstModeDerivResolver]
  simp only [blownBase]
  change
    firstModeMeanZero 2 -
        minimalChiLin •
          ((1 / 2 : ℝ) •
            ((1 / (1 + Real.pi ^ 2) : ℝ) •
              firstModeMeanZero 2)) =
      0
  rw [← mul_smul, ← mul_smul]
  have hden : 1 + Real.pi ^ 2 ≠ 0 := by positivity
  unfold minimalChiLin
  field_simp
  simp
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open scoped Topology
theorem eventually_blownResidual_minimalSteadyImplicitBranch :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      blownResidual (a, minimalSteadyImplicitBranch a) = 0 := by
  have h :=
    @ContDiffAt.eventually_apply_implicitFunction
      ℝ inferInstance
      ℝ inferInstance inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace branchImplicitCompleteSpace
      BranchSpace BranchSpace.normedAddCommGroup
        BranchSpace.normedSpace (meanZeroEvenRealWACompleteSpace 2)
      blownBase blownResidual 3
      blownResidual_contDiffAt (by norm_num)
      blownResidual_partial_isInvertible
  have hsimpa := h
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [blownResidual_base] at hsimpa ⊢; exact hsimpa)
theorem minimalSteadyImplicitBranch_contDiffAt :
    @ContDiffAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      3 minimalSteadyImplicitBranch 0 := by
  exact
    @ContDiffAt.contDiffAt_implicitFunction
      ℝ inferInstance
      ℝ inferInstance inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace branchImplicitCompleteSpace
      BranchSpace BranchSpace.normedAddCommGroup
        BranchSpace.normedSpace (meanZeroEvenRealWACompleteSpace 2)
      blownBase blownResidual 3
      blownResidual_contDiffAt (by norm_num)
      blownResidual_partial_isInvertible
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology
theorem derivative_inverseDeriv_symbol (n : ℤ) :
    (Complex.I * Real.pi * (n : ℂ)) * inverseDerivSymbol n =
      if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [inverseDerivSymbol, if_neg hn, if_neg hn]
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn
    field_simp [hpi, hnC]
theorem oddImag_coeff_zero {r : ℕ} (a : OddImagWA r) :
    a.1.toFun 0 = 0 := by
  have h := OddImagWA.coeff_neg a 0
  simp only [neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h
theorem derivative21_inverseDerivative (a : OddImagWA 2) :
    derivative21CLM
        (inverseDerivativeCLM a).1.1 =
      incl21 a.1 := by
  apply WA.ext
  funext n
  rw [derivative21CLM_coeff,
    inverseDerivativeToMeanZeroCLM_coeff, incl21_toFun,
    ← mul_assoc, derivative_inverseDeriv_symbol]
  split_ifs with hn
  · subst n
    rw [oddImag_coeff_zero]
    simp
  · simp
theorem derivative_projectedInverse_rawFlux
    (p : BranchVariables) :
    branchDerivativeAmbientCLM
        (projectedInverseDerivativeCLM (blownRawFlux p)) =
      incl21 (blownRawFlux p) := by
  change
    derivative21CLM
        (inverseDerivativeCLM (blownFlux p)).1.1 =
      incl21 (blownRawFlux p)
  rw [derivative21_inverseDerivative]
  congr 1
  rw [blownFlux_eq_raw]
  exact blownRawFluxOddImag_coe p
theorem denominator_mul_rawFlux
    (p : BranchVariables) (hu : IsUnit (blownDenominator p)) :
    blownDenominator p * blownRawFlux p =
      blownPopulation p ^ 3 *
        branchDerivResolverAmbientCLM (blownProfile p) := by
  unfold blownRawFlux blownMobility
  calc
    blownDenominator p *
          (blownPopulation p ^ 3 *
            Ring.inverse (blownDenominator p) *
              branchDerivResolverAmbientCLM (blownProfile p)) =
        (blownDenominator p *
          Ring.inverse (blownDenominator p)) *
            (blownPopulation p ^ 3 *
              branchDerivResolverAmbientCLM (blownProfile p)) := by
          ring
    _ = _ := by
      rw [Ring.mul_inverse_cancel _ hu, one_mul]
theorem blownResidual_zero_imp_polynomialFlux_zero
    {p : BranchVariables} (hzero : blownResidual p = 0)
    (hu : IsUnit (blownDenominator p)) :
    blownPolynomialFluxResidual p = 0 := by
  have hprofile :
      blownProfile p =
        branchSensitivityCLM p •
          projectedInverseDerivativeCLM (blownRawFlux p) := by
    exact sub_eq_zero.mp hzero
  have hderiv :
      branchDerivativeAmbientCLM (blownProfile p) =
        branchSensitivityCLM p • incl21 (blownRawFlux p) := by
    rw [hprofile, map_smul, derivative_projectedInverse_rawFlux]
  unfold blownPolynomialFluxResidual
  rw [hderiv, mul_smul_comm]
  rw [← map_mul, denominator_mul_rawFlux p hu, map_mul]
  change
    branchSensitivityCLM p •
          (incl21 (blownPopulation p ^ 3) *
            incl21
              (branchDerivResolverAmbientCLM (blownProfile p))) -
        branchSensitivityCLM p •
          (incl21 (blownPopulation p ^ 3) *
            incl21
              (branchDerivResolverAmbientCLM (blownProfile p))) =
      0
  exact sub_self _
theorem minimalSteadyBranchPoint_contDiffAt :
    @ContDiffAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchVariables branchVariablesNormedAddCommGroup
        branchVariablesNormedSpace
      3 minimalSteadyBranchPoint 0 := by
  have hid : ContDiffAt ℝ 3 (fun a : ℝ => a) 0 :=
    contDiffAt_id
  exact
    @ContDiffAt.prodMk
      ℝ ℝ ℝ BranchImplicit
      inferInstance
      inferInstance inferInstance
      inferInstance inferInstance
      branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      0 3 (fun a : ℝ => a) minimalSteadyImplicitBranch
      hid minimalSteadyImplicitBranch_contDiffAt
theorem eventually_isUnit_minimalSteady_denominator :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      IsUnit (blownDenominator (minimalSteadyBranchPoint a)) := by
  have hcont :
      ContinuousAt
        (fun a : ℝ =>
          blownDenominator (minimalSteadyBranchPoint a)) 0 :=
    blownDenominator_contDiff.continuous.continuousAt.comp'
      minimalSteadyBranchPoint_contDiffAt.continuousAt
  apply hcont.eventually
  have hsimpa := (Units.isOpen.mem_nhds isUnit_two_smul_one)
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [minimalSteadyBranchPoint_zero,
    blownDenominator_base] at hsimpa ⊢; exact hsimpa)
theorem eventually_blownPolynomialFluxResidual_branch :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      blownPolynomialFluxResidual (minimalSteadyBranchPoint a) = 0 := by
  filter_upwards
    [eventually_blownResidual_minimalSteadyImplicitBranch,
      eventually_isUnit_minimalSteady_denominator] with a hzero hu
  exact blownResidual_zero_imp_polynomialFlux_zero hzero hu
theorem minimalSteadyImplicitBranch_hasDerivAt :
    HasDerivAt minimalSteadyImplicitBranch
      minimalImplicitFirstJet 0 := by
  have hd :=
    @ContDiffAt.differentiableAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      minimalSteadyImplicitBranch 0 3
      minimalSteadyImplicitBranch_contDiffAt (by norm_num)
  exact
    @DifferentiableAt.hasDerivAt
      ℝ inferInstance BranchImplicit
      branchImplicitNormedAddCommGroup branchImplicitNormedSpace
      minimalSteadyImplicitBranch 0 hd
theorem implicitSensitivity_comp_hasDerivAt
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt
      (fun t : ℝ => implicitSensitivityCLM (q t))
      (implicitSensitivityCLM q') a := by
  have hcomp :=
    @HasFDerivAt.comp
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
      branchImplicitNormedSpace
      ℝ inferInstance inferInstance
      q (ContinuousLinearMap.toSpanSingleton ℝ q') a
      (fun x : BranchImplicit => implicitSensitivityCLM x)
      implicitSensitivityCLM
      implicitSensitivityCLM.hasFDerivAt hq.hasFDerivAt
  have hsimpa := hcomp.hasDerivAt
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hsimpa ⊢; exact hsimpa)
set_option backward.isDefEq.respectTransparency false in
theorem directionPolynomialFlux_eq_blown
    (a : ℝ) (q : BranchImplicit) :
    directionPolynomialFlux a q =
      blownPolynomialFluxResidual (a, q) := by
  unfold directionPolynomialFlux directionDenominator21
    directionPopulation21 directionProfile21
    directionResolved21 directionDerivative21
    directionDerivResolved21 blownPolynomialFluxResidual
  simp only [blownDenominator, blownPopulation, blownProfile_apply,
    branchAmplitudeCLM_apply, branchSensitivityCLM_apply,
    map_add, map_one, map_pow,
    branchProfileAmbient21CLM, branchResolvedAmbient21CLM,
    branchDerivativeAmbientCLM, branchDerivResolvedAmbient21CLM,
    implicitProfileAmbient21CLM, implicitResolvedAmbient21CLM,
    implicitDerivativeAmbient21CLM,
    implicitDerivResolvedAmbient21CLM,
    ContinuousLinearMap.comp_apply, implicitProfileDerivativeCLM_apply]
  rfl
theorem eventually_directionPolynomialFlux_branch :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      directionPolynomialFlux a
        (minimalSteadyImplicitBranch a) = 0 := by
  filter_upwards
    [eventually_blownPolynomialFluxResidual_branch] with a ha
  rw [directionPolynomialFlux_eq_blown]
  simpa only [minimalSteadyBranchPoint] using ha
theorem implicitWA1_comp_hasDerivAt
    (L : BranchImplicit →L[ℝ] WA 1)
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt (fun t : ℝ => L (q t)) (L q') a := by
  have hcomp :=
    @HasFDerivAt.comp
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
      branchImplicitNormedSpace
      (WA 1) inferInstance inferInstance
      q (ContinuousLinearMap.toSpanSingleton ℝ q') a
      (fun x : BranchImplicit => L x) L
      L.hasFDerivAt hq.hasFDerivAt
  have hsimpa := hcomp.hasDerivAt
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hsimpa ⊢; exact hsimpa)
theorem implicitWA1_const_add_comp_hasDerivAt
    (c : WA 1) (L : BranchImplicit →L[ℝ] WA 1)
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt (fun t : ℝ => c + L (q t)) (L q') a :=
  HasDerivAt.const_add c (implicitWA1_comp_hasDerivAt L hq)
theorem directionPolynomialFlux_hasDerivAt
    {q : ℝ → BranchImplicit} {qdot : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q qdot a) :
    HasDerivAt
      (fun t : ℝ => directionPolynomialFlux t (q t))
      (directionPolynomialFirstJet a (q a) qdot) a := by
  have ha : HasDerivAt (fun t : ℝ => t) 1 a :=
    hasDerivAt_id a
  have hH :
      HasDerivAt (fun t : ℝ => directionProfile21 (q t))
        (implicitProfileAmbient21CLM qdot) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchProfileAmbient21CLM (firstModeMeanZero 2))
      implicitProfileAmbient21CLM hq
  have hR :
      HasDerivAt (fun t : ℝ => directionResolved21 (q t))
        (implicitResolvedAmbient21CLM qdot) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchResolvedAmbient21CLM (firstModeMeanZero 2))
      implicitResolvedAmbient21CLM hq
  have hD :
      HasDerivAt (fun t : ℝ => directionDerivative21 (q t))
        (implicitDerivativeAmbient21CLM qdot) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchDerivativeAmbientCLM (firstModeMeanZero 2))
      implicitDerivativeAmbient21CLM hq
  have hDR :
      HasDerivAt (fun t : ℝ => directionDerivResolved21 (q t))
        (implicitDerivResolvedAmbient21CLM qdot) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchDerivResolvedAmbient21CLM (firstModeMeanZero 2))
      implicitDerivResolvedAmbient21CLM hq
  have hpopulation :
      HasDerivAt
        (fun t : ℝ => directionPopulation21 t (q t))
        (directionPopulationDot a (q a) qdot) a := by
    have hp := HasDerivAt.const_add (1 : WA 1) (ha.smul hH)
    convert hp using 1 <;> (try rfl)
    · simp only [directionPopulationDot, one_smul]
      abel
  have hdenominator :
      HasDerivAt
        (fun t : ℝ => directionDenominator21 t (q t))
        (directionDenominatorDot a (q a) qdot) a := by
    have hd := HasDerivAt.const_add
      ((2 : ℝ) • (1 : WA 1)) (ha.smul hR)
    convert hd using 1 <;> (try rfl)
    · simp only [directionDenominatorDot, one_smul]
      abel
  have hpopulationCube :
      HasDerivAt
        (fun t : ℝ => directionPopulation21 t (q t) ^ 3)
        (directionPopulationCubeDot a (q a) qdot) a := by
    have hsimpa := hpopulation.pow 3
    exact hsimpa
  have hcore :
      HasDerivAt
        (fun t : ℝ => directionFluxCore t (q t))
        (directionFluxCoreDot a (q a) qdot) a := by
    have hsimpa := hpopulationCube.mul hDR
    exact hsimpa
  have hchi :
      HasDerivAt (fun t : ℝ => (q t).2) qdot.2 a :=
    implicitSensitivity_comp_hasDerivAt hq
  have hleft :
      HasDerivAt
        (fun t : ℝ =>
          directionDenominator21 t (q t) *
            directionDerivative21 (q t))
        (directionDenominatorDot a (q a) qdot *
            directionDerivative21 (q a) +
          directionDenominator21 a (q a) *
            implicitDerivativeAmbient21CLM qdot) a :=
    hdenominator.mul hD
  have hright :
      HasDerivAt
        (fun t : ℝ => (q t).2 • directionFluxCore t (q t))
        (qdot.2 • directionFluxCore a (q a) +
          (q a).2 • directionFluxCoreDot a (q a) qdot) a := by
    have hsimpa := hchi.smul hcore
    first
      | exact hsimpa
      | (have hsimpa := hsimpa; simp only [add_comm] at hsimpa ⊢; exact hsimpa)
  have hsimpa := hleft.sub hright
  exact hsimpa
theorem minimalDirectionPolynomial_hasDerivAt :
    HasDerivAt minimalDirectionPolynomial
      (directionPolynomialFirstJet 0 implicitBase
        minimalImplicitFirstJet) 0 := by
  have hsimpa := directionPolynomialFlux_hasDerivAt
        minimalSteadyImplicitBranch_hasDerivAt
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [
    minimalSteadyImplicitBranch_base] at hsimpa ⊢; exact hsimpa)
theorem minimalDirectionPolynomialFirstJet_zero :
    directionPolynomialFirstJet 0 implicitBase
      minimalImplicitFirstJet = 0 := by
  have heq :
      minimalDirectionPolynomial =ᶠ[𝓝 (0 : ℝ)]
        (fun _ : ℝ => (0 : WA 1)) := by
    have hsimpa := eventually_directionPolynomialFlux_branch
    exact hsimpa
  calc
    directionPolynomialFirstJet 0 implicitBase
        minimalImplicitFirstJet =
        deriv minimalDirectionPolynomial 0 :=
      minimalDirectionPolynomial_hasDerivAt.deriv.symm
    _ = deriv (fun _ : ℝ => (0 : WA 1)) 0 :=
      heq.deriv_eq
    _ = 0 := by simp
theorem wConv_twoMode_left
    (f g : ℤ → ℂ)
    (hf : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → f n = 0)
    (n : ℤ) :
    wConv f g n =
      f 1 * g (n - 1) + f (-1) * g (n + 1) := by
  have hpoint :
      (fun m : ℤ => f m * g (n - m)) =
        (fun m : ℤ =>
          (if m = 1 then f 1 * g (n - 1) else 0) +
            (if m = -1 then f (-1) * g (n + 1) else 0)) := by
    funext m
    by_cases hm1 : m = 1
    · subst m
      simp
    · by_cases hmn1 : m = -1
      · subst m
        simp
      · rw [hf m hm1 hmn1]
        simp [hm1, hmn1]
  have hs1 :
      Summable
        (fun m : ℤ =>
          if m = 1 then f 1 * g (n - 1) else 0) := by
    apply summable_of_hasFiniteSupport
    exact (Set.finite_singleton (1 : ℤ)).subset (by
      intro m hm
      simp only [Set.mem_singleton_iff]
      by_contra hne
      apply hm
      simp [hne])
  have hsn1 :
      Summable
        (fun m : ℤ =>
          if m = -1 then f (-1) * g (n + 1) else 0) := by
    apply summable_of_hasFiniteSupport
    exact (Set.finite_singleton (-1 : ℤ)).subset (by
      intro m hm
      simp only [Set.mem_singleton_iff]
      by_contra hne
      apply hm
      simp [hne])
  rw [wConv, hpoint, hs1.tsum_add hsn1]
  simp
theorem firstMode_support
    (n : ℤ) (hn1 : n ≠ 1) (hn1' : n ≠ -1) :
    firstModeSeq n = 0 := by
  simp [firstModeSeq, hn1, hn1']
theorem directionProfile21_base_support
    (n : ℤ) (hn1 : n ≠ 1) (hn1' : n ≠ -1) :
    (directionProfile21 implicitBase).toFun n = 0 := by
  rw [directionProfile21_base_coeff,
    firstMode_support n hn1 hn1']
theorem directionResolved21_base_support
    (n : ℤ) (hn1 : n ≠ 1) (hn1' : n ≠ -1) :
    (directionResolved21 implicitBase).toFun n = 0 := by
  rw [directionResolved21_base_coeff,
    firstMode_support n hn1 hn1', mul_zero]
theorem directionDerivative21_base_support
    (n : ℤ) (hn1 : n ≠ 1) (hn1' : n ≠ -1) :
    (directionDerivative21 implicitBase).toFun n = 0 := by
  rw [directionDerivative21_base_coeff,
    firstMode_support n hn1 hn1', mul_zero]
theorem directionDerivResolved21_base_support
    (n : ℤ) (hn1 : n ≠ 1) (hn1' : n ≠ -1) :
    (directionDerivResolved21 implicitBase).toFun n = 0 := by
  rw [directionDerivResolved21_base_coeff,
    firstMode_support n hn1 hn1', mul_zero]
theorem mul_coeff_one_of_twoMode
    (a b : WA 1)
    (ha : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → a.toFun n = 0)
    (hb : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → b.toFun n = 0) :
    (a * b).toFun 1 = 0 := by
  change wConv a.toFun b.toFun 1 = 0
  rw [wConv_twoMode_left a.toFun b.toFun ha]
  change
    a.toFun 1 * b.toFun 0 +
      a.toFun (-1) * b.toFun 2 = 0
  rw [hb 0 (by norm_num) (by norm_num),
    hb 2 (by norm_num) (by norm_num)]
  simp
theorem directionPolynomialFirstJet_base_formula
    (qdot : BranchImplicit) :
    directionPolynomialFirstJet 0 implicitBase qdot =
      directionResolved21 implicitBase *
          directionDerivative21 implicitBase +
        (2 : ℝ) • implicitDerivativeAmbient21CLM qdot -
        (qdot.2 • directionDerivResolved21 implicitBase +
          minimalChiLin •
            (((3 : WA 1) * directionProfile21 implicitBase) *
                directionDerivResolved21 implicitBase +
              implicitDerivResolvedAmbient21CLM qdot)) := by
  unfold directionPolynomialFirstJet directionDenominatorDot
    directionFluxCore directionFluxCoreDot
    directionPopulationCubeDot directionPopulationDot
    directionDenominator21 directionPopulation21
  simp only [zero_smul, add_zero, implicitBase,
    one_pow, pow_two, one_mul]
  rw [smul_mul_assoc, one_mul]
  ring_nf
theorem three_mul_eq_add (x : WA 1) :
    (3 : WA 1) * x = x + x + x := by
  ring
theorem real_smul_coeff (c : ℝ) (x : WA 1) (n : ℤ) :
    (c • x).toFun n = (c : ℂ) * x.toFun n := by
  rfl
end Chemotaxis.M3Counterexample
end
end

open Chemotaxis
open Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology

theorem solution :
    minimalSensitivityFirstJet = 0 := by
  let H := directionProfile21 implicitBase
  let R := directionResolved21 implicitBase
  let D := directionDerivative21 implicitBase
  let DR := directionDerivResolved21 implicitBase
  have hRD : (R * D).toFun 1 = 0 := by
    exact mul_coeff_one_of_twoMode R D
      directionResolved21_base_support
      directionDerivative21_base_support
  have hHDR : (H * DR).toFun 1 = 0 := by
    exact mul_coeff_one_of_twoMode H DR
      directionProfile21_base_support
      directionDerivResolved21_base_support
  have h3HDR : (((3 : WA 1) * H) * DR).toFun 1 = 0 := by
    rw [three_mul_eq_add, add_mul, add_mul]
    simp only [WA.add_toFun, Pi.add_apply, hHDR, add_zero]
  have helem :
      R * D +
          (2 : ℝ) •
            implicitDerivativeAmbient21CLM minimalImplicitFirstJet -
          (minimalSensitivityFirstJet • DR +
            minimalChiLin •
              (((3 : WA 1) * H) * DR +
                implicitDerivResolvedAmbient21CLM
                  minimalImplicitFirstJet)) =
        0 := by
    exact
      (directionPolynomialFirstJet_base_formula
        minimalImplicitFirstJet).symm.trans
          minimalDirectionPolynomialFirstJet_zero
  have hc := congrArg (fun x : WA 1 => x.toFun 1) helem
  simp only [WA.add_toFun, WA.sub_toFun, real_smul_coeff,
    Pi.add_apply, Pi.sub_apply,
    WA.zero_toFun, Pi.zero_apply] at hc
  rw [hRD, h3HDR,
    implicitDerivativeAmbient21CLM_coeff,
    implicitDerivResolvedAmbient21CLM_coeff,
    FirstComplementWA.coeff_one] at hc
  simp only [mul_zero, add_zero, zero_sub] at hc
  dsimp [DR] at hc
  change
    -((minimalSensitivityFirstJet : ℂ) *
      (directionDerivResolved21 implicitBase).toFun 1) = 0 at hc
  have hDR :
      (directionDerivResolved21 implicitBase).toFun 1 ≠ 0 := by
    rw [directionDerivResolved21_base_coeff, firstModeSeq_one]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero
      Complex.I_ne_zero ?_) ?_) ?_
    · simp
    · norm_num only [one_mul]
      exact_mod_cast (one_div_ne_zero (ne_of_gt (by positivity :
        (0 : ℝ) < 1 + Real.pi ^ 2)))
    · norm_num
  have hmul :
      (minimalSensitivityFirstJet : ℂ) *
          (directionDerivResolved21 implicitBase).toFun 1 = 0 := by
    exact neg_eq_zero.mp hc
  have hcast : (minimalSensitivityFirstJet : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hDR
  exact_mod_cast hcast
