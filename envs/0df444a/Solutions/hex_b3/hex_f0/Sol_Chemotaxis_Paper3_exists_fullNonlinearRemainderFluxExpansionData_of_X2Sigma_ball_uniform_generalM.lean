-- Prove2me | solution 1 for Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform_generalM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:06:36.307543+00:00
-- url     : https://prove2.me/submissions/8ca9066c-8a5d-4c4e-9207-96d9950cbfc4

import Definitions.hex_90.hex_d3.Def_Chemotaxis_Paper2_IntervalMildSourceDecay
import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_3f.hex_38.Def_Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
import Definitions.hex_b4.hex_a3.Def_Chemotaxis_Paper3_IntervalDomainLogisticRemainderCoeffs
import Definitions.hex_30.hex_72.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxRemainder
import Definitions.hex_c9.hex_e7.Def_Chemotaxis_Paper3_IntervalDomainSensitivityDerivative
import Definitions.hex_38.hex_61.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
import Definitions.hex_bd.hex_2a.Def_Chemotaxis_Paper3_IntervalDomainWeakH2Algebra
import Mathlib
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_e3.hex_8b.Thm_Chemotaxis_Paper3_exists_fluxExpansionL2Data_of_strong_slice_generalM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FluxExpansionPowerFactor_one_le (p : CM2Params) (uStar : ℝ) :
    1 ≤ paper3FluxExpansionPowerFactor p uStar := by
  exact le_max_left _ _
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On the closed interval, the chemical gradient of an `intervalDomainM`
solution is the exact sum of the resolved linear and nonlinear gradients. -/
theorem solution_lift_v_deriv_eq_signalGradientComponents_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar)
    (H : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x =
      paper3LinearSignalGradient p uStar (u t) x +
        paper3QuadraticSignalGradient p uStar (u t) x := by
  let xp : intervalDomainPoint := ⟨x, hx⟩
  have hvgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hx
  rw [resolverGradReal_eq p (u t) xp] at hvgrad
  have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
    p uStar (u t) H.linear_integrable H.remainder_integrable
    H.source_sq_summable H.equilibrium_source_sq_summable
    H.linear_source_sq_summable H.remainder_source_sq_summable xp
  have hconst := intervalNeumannResolverRGrad_const p uStar xp
  dsimp [xp] at hvgrad hsplit hconst
  linarith
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem IntervalDomainX2SigmaRealizationBounds.local_envelope_bounds
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (H : IntervalDomainX2SigmaRealizationBounds sigma uStar w)
    (hsmall : intervalDomainX2SigmaDistance sigma uStar w ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    let M := intervalDomainX2SigmaC1Envelope sigma *
      intervalDomainX2SigmaDistance sigma uStar w
    0 ≤ M ∧ M ≤ 1 ∧
      (∀ x, |w x - uStar| ≤ M) ∧
      (∀ x, intervalDomain.gradNorm (fun y => w y - uStar) x ≤ M) := by
  dsimp only
  let C := intervalDomainX2SigmaC1Envelope sigma
  let d := intervalDomainX2SigmaDistance sigma uStar w
  have hC : 0 < C := intervalDomainX2SigmaC1Envelope_pos sigma
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsmallOne : d ≤ 1 / C :=
    hsmall.trans (min_le_right _ _)
  have hM1 : C * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsmallOne hC.le
    field_simp [hC.ne'] at this
    exact this
  have hvalueTrace : intervalDomainX2SigmaValueTrace sigma ≤ C := by
    dsimp [C, intervalDomainX2SigmaC1Envelope]
    linarith [intervalDomainX2SigmaDerivativeTrace_nonneg sigma]
  have hderivTrace : intervalDomainX2SigmaDerivativeTrace sigma ≤ C := by
    dsimp [C, intervalDomainX2SigmaC1Envelope]
    linarith [intervalDomainX2SigmaValueTrace_nonneg sigma]
  refine ⟨mul_nonneg hC.le hd, hM1, ?_, ?_⟩
  · intro x
    calc
      |w x - uStar| ≤ intervalDomainX2SigmaValueTrace sigma * d := H.value_bound x
      _ ≤ C * d := mul_le_mul_of_nonneg_right hvalueTrace hd
  · intro x
    calc
      intervalDomain.gradNorm (fun y => w y - uStar) x ≤
          intervalDomainX2SigmaDerivativeTrace sigma * d := H.gradient_bound x
      _ ≤ C * d := mul_le_mul_of_nonneg_right hderivTrace hd
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_source_contDiffOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 2 (fun x : ℝ => p.ν * intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := by
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hne : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ≠ 0 := by
    intro x hx
    exact ne_of_gt (by
      simpa [intervalDomainLift, hx] using
        (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2))
  have hpow : ContDiffOn ℝ 2
      (fun x : ℝ => intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := huC2.rpow_const_of_ne hne
  exact hpow.const_smul p.ν |>.congr (fun x _ => by rw [smul_eq_mul])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_source_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  simpa [intervalDomainLift, hx] using
    (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Both eliminated elliptic source components are genuine weak `H²_N`
profiles on every faithful general-`m` positive classical slice. -/
theorem paper3SignalSourceRegularity_of_classical_slice_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar) :
    Nonempty
      (ResolvedSourceProfileRegularity
          (paper3IntervalEllipticLinearProfile p uStar (u t)) ×
        ResolvedSourceProfileRegularity
          (paper3IntervalEllipticRemainderProfile p uStar (u t))) := by
  let phi : ℝ → ℝ := paper3IntervalPerturbationProfile uStar (u t)
  let lin : ℝ → ℝ := paper3IntervalEllipticLinearProfile p uStar (u t)
  let src : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ
  let eqSrc : ℝ → ℝ := fun _x => p.ν * uStar ^ p.γ
  let quad : ℝ → ℝ := paper3IntervalEllipticRemainderProfile p uStar (u t)
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  obtain ⟨huN0, huN1⟩ := (hsol.regularity.2.2.2.1 t ht).1
  have hubc0 : deriv (intervalDomainLift (u t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ht).1.2.1
  have hubc1 : deriv (intervalDomainLift (u t)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ht).1.2.2
  have hphiC2 : ContDiffOn ℝ 2 phi (Set.Icc (0 : ℝ) 1) := by
    exact huC2.sub contDiffOn_const
  have hlinC2 : ContDiffOn ℝ 2 lin (Set.Icc (0 : ℝ) 1) := by
    exact contDiffOn_const.mul (huC2.sub contDiffOn_const)
  have hlinDeriv : deriv lin = fun x =>
      (p.ν * paper3PowerDeriv p.γ uStar) *
        deriv (intervalDomainLift (u t)) x := by
    funext x
    change deriv (fun y =>
      (p.ν * paper3PowerDeriv p.γ uStar) *
        (intervalDomainLift (u t) y - uStar)) x = _
    rw [deriv_const_mul_field, deriv_sub_const]
  have hlinN0 : Filter.Tendsto (deriv lin)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    rw [hlinDeriv]
    simpa using tendsto_const_nhds.mul huN0
  have hlinN1 : Filter.Tendsto (deriv lin)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    rw [hlinDeriv]
    simpa using tendsto_const_nhds.mul huN1
  have hlinbc0 : deriv lin 0 = 0 := by
    rw [hlinDeriv]
    change (p.ν * paper3PowerDeriv p.γ uStar) *
      deriv (intervalDomainLift (u t)) 0 = 0
    rw [hubc0, mul_zero]
  have hlinbc1 : deriv lin 1 = 0 := by
    rw [hlinDeriv]
    change (p.ν * paper3PowerDeriv p.γ uStar) *
      deriv (intervalDomainLift (u t)) 1 = 0
    rw [hubc1, mul_zero]
  let HlinWeak : IntervalWeakH2Neumann lin :=
    intervalWeakH2Neumann_of_contDiffOn
      hlinC2 hlinN0 hlinN1 hlinbc0 hlinbc1
  have hlinCont : ContinuousOn lin (Set.Icc (0 : ℝ) 1) := hlinC2.continuousOn
  let Hlin : ResolvedSourceProfileRegularity lin :=
    resolvedSourceProfileRegularity_of_weakH2 HlinWeak hlinCont
  have hsrcC2 : ContDiffOn ℝ 2 src (Set.Icc (0 : ℝ) 1) := by
    simpa [src] using intervalDomainM_source_contDiffOn_Icc hsol ht
  have hsrcPos := intervalDomainM_source_pos_Icc hsol ht
  obtain ⟨hsrcN0, hsrcN1⟩ :=
    Chemotaxis.IntervalMildSourceDecay.powerSource_deriv_tendsto_endpoint_of_neumann
      huC2 hsrcPos huN0 huN1
  have hsrcbc0 : deriv src 0 = 0 := by
    simpa [src] using
      Chemotaxis.IntervalMildSourceDecay.powerSource_deriv_endpoint_eq_zero
        (p := p) hsrcPos (Or.inl rfl)
  have hsrcbc1 : deriv src 1 = 0 := by
    simpa [src] using
      Chemotaxis.IntervalMildSourceDecay.powerSource_deriv_endpoint_eq_zero
        (p := p) hsrcPos (Or.inr rfl)
  let HsrcWeak : IntervalWeakH2Neumann src :=
    intervalWeakH2Neumann_of_contDiffOn
      hsrcC2 hsrcN0 hsrcN1 hsrcbc0 hsrcbc1
  let HeqWeak : IntervalWeakH2Neumann eqSrc := intervalWeakH2Neumann_const _
  have hsrcInt : IntervalIntegrable src volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsrcC2.continuousOn
  have heqInt : IntervalIntegrable eqSrc volume 0 1 :=
    intervalIntegrable_const
  have hlinInt : IntervalIntegrable lin volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinCont
  let HsrcMinusEq : IntervalWeakH2Neumann (fun x => src x - eqSrc x) :=
    Chemotaxis.Paper3.IntervalWeakH2Neumann.sub HsrcWeak HeqWeak hsrcInt heqInt
  let HquadRaw : IntervalWeakH2Neumann
      (fun x => (src x - eqSrc x) - lin x) :=
    Chemotaxis.Paper3.IntervalWeakH2Neumann.sub
      HsrcMinusEq HlinWeak (hsrcInt.sub heqInt) hlinInt
  have hquadEq : (fun x => (src x - eqSrc x) - lin x) = quad := by
    funext x
    dsimp [src, eqSrc, lin, quad, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile, paper3IntervalEllipticRemainderProfile,
      paper3EllipticSourceRemainder, paper3PowerLinearizationRemainder]
    ring
  have HquadWeak : IntervalWeakH2Neumann quad := by
    rw [← hquadEq]
    exact HquadRaw
  have hquadCont : ContinuousOn quad (Set.Icc (0 : ℝ) 1) := by
    rw [← hquadEq]
    exact (hsrcC2.continuousOn.sub continuousOn_const).sub hlinCont
  let Hquad : ResolvedSourceProfileRegularity quad :=
    resolvedSourceProfileRegularity_of_weakH2 HquadWeak hquadCont
  exact ⟨⟨by simpa [lin] using Hlin, by simpa [quad] using Hquad⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact physical resolver split data are automatic on every faithful
general-`m` positive classical slice. -/
theorem intervalSolutionSignalSplitData_of_classical_slice_generalM
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    IntervalSolutionSignalSplitData p uStar (u t) := by
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have huCont := huC2.continuousOn
  let lin : ℝ → ℝ := paper3IntervalEllipticLinearProfile p uStar (u t)
  let src : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ
  let eqSrc : ℝ → ℝ := fun _x => p.ν * uStar ^ p.γ
  let quad : ℝ → ℝ := paper3IntervalEllipticRemainderProfile p uStar (u t)
  have hlinCont : ContinuousOn lin (Set.Icc (0 : ℝ) 1) := by
    dsimp [lin, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile]
    exact continuousOn_const.mul (huCont.sub continuousOn_const)
  have hsrcCont : ContinuousOn src (Set.Icc (0 : ℝ) 1) := by
    simpa [src] using (intervalDomainM_source_contDiffOn_Icc hsol ht).continuousOn
  have hquadEq : (fun x => (src x - eqSrc x) - lin x) = quad := by
    funext x
    dsimp [src, eqSrc, lin, quad, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile, paper3IntervalEllipticRemainderProfile,
      paper3EllipticSourceRemainder, paper3PowerLinearizationRemainder]
    ring
  have hquadCont : ContinuousOn quad (Set.Icc (0 : ℝ) 1) := by
    rw [← hquadEq]
    exact (hsrcCont.sub continuousOn_const).sub hlinCont
  have hlinLp : MemLp lin 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlinCont
  have hquadLp : MemLp quad 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hquadCont
  have hlinSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hlinLp).1
  have hquadSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hquadLp).1
  let srcEq : ℝ → ℝ := fun x =>
    p.ν * intervalDomainLift (fun _ : intervalDomainPoint => uStar) x ^ p.γ
  have hconstCont : ContinuousOn
      (intervalDomainLift (fun _ : intervalDomainPoint => uStar))
      (Set.Icc (0 : ℝ) 1) := by
    have hc : ContinuousOn (fun _x : ℝ => uStar)
        (Set.Icc (0 : ℝ) 1) := continuousOn_const
    refine hc.congr ?_
    intro x hx
    simp [intervalDomainLift, hx]
  have hsrcEqCont : ContinuousOn srcEq (Set.Icc (0 : ℝ) 1) := by
    dsimp [srcEq]
    exact continuousOn_const.mul
      (hconstCont.rpow_const (fun _ _ => Or.inr p.hγ.le))
  have hsrcLp : MemLp src 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hsrcCont
  have hsrcEqLp : MemLp srcEq 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hsrcEqCont
  have hsrcSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hsrcLp).1
  have hsrcEqSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hsrcEqLp).1
  refine
    { linear_integrable := by
        apply ContinuousOn.intervalIntegrable
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinCont
      remainder_integrable := by
        apply ContinuousOn.intervalIntegrable
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hquadCont
      source_sq_summable := by
        refine hsrcSum.congr (fun k => ?_)
        rw [show (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p (u t) k).re =
            cosineCoeffs src k by
          simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re, cosineCoeffs, src]]
      equilibrium_source_sq_summable := by
        refine hsrcEqSum.congr (fun k => ?_)
        rw [show (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p
            (fun _ : intervalDomainPoint => uStar) k).re = cosineCoeffs srcEq k by
          simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re, cosineCoeffs, srcEq]]
      linear_source_sq_summable := by
        simpa [paper3LinearEllipticSourceCoeffReal, lin] using hlinSum
      remainder_source_sq_summable := by
        simpa [paper3QuadraticEllipticSourceCoeffReal, quad] using hquadSum }
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugateCosineSeries
open Chemotaxis.IntervalPicardLimitCoeffConv
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The eliminated linear signal flux realizes the paper-faithful general-`m`
chemotaxis correction in the full modal growth rate.  Unlike the legacy
wrapper, this identity does not specialize the population exponent to one. -/
theorem paper3LinearChemFlux_mode_eq_growthCorrection_generalM
    (p : CM2Params)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1))
    (hsource_lin : Summable fun n : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar (u t) n) ^ 2) :
    -p.χ₀ * (((k : ℝ) * Real.pi) *
        intervalSineInner
          (fun x =>
            uStar ^ p.m * paper3SensitivityFactor p.β vStar *
              paper3LinearSignalGradient p uStar (u t) x) k) =
      (unitIntervalCosineEigenvalue k +
          unitIntervalLinearizedGrowth p uStar vStar k + p.a * p.α) *
        paper3PerturbationCoeffM u uStar t k := by
  rw [intervalSineInner_const_mul_p3]
  unfold paper3LinearSignalGradient
  rw [intervalSineInner_paper3ResolvedSourceGradient p hsource_lin k]
  rw [paper3LinearEllipticSourceCoeffReal_eq_perturbationCoeffM
    p uStar u t k hUcont]
  simp only [paper3SensitivityFactor]
  have hu : 0 < uStar := heq.u_pos
  have hvbase : 0 < 1 + vStar := by linarith [heq.v_nonneg]
  have hmu : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue k :=
    intervalNeumannResolver_denom_pos p k
  have hpowU :
      uStar ^ p.m * uStar ^ (p.γ - 1) =
        uStar ^ (p.m + p.γ - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hpowV :
      (1 + vStar) ^ (-p.β) = 1 / (1 + vStar) ^ p.β := by
    simpa [one_div] using Real.rpow_neg hvbase.le p.β
  simp only [unitIntervalLinearizedGrowth, sigma,
    unitIntervalCosineEigenvalue, unitIntervalNeumannSpectrum,
    paper3PowerDeriv, intervalNeumannResolverGradWeight]
  rw [hpowV]
  field_simp [ne_of_gt hmu, ne_of_gt (Real.rpow_pos_of_pos hvbase p.β)]
  ring_nf at hpowU ⊢
  have hcombine :
      uStar ^ p.m * p.γ * uStar ^ (-1 + p.γ) =
        p.γ * uStar ^ (-1 + p.γ + p.m) := by
    calc
      uStar ^ p.m * p.γ * uStar ^ (-1 + p.γ) =
          p.γ * (uStar ^ p.m * uStar ^ (-1 + p.γ)) := by ring
      _ = p.γ * uStar ^ (-1 + p.γ + p.m) := by rw [hpowU]
  rw [hcombine]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugateCosineSeries
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- After subtracting the paper-faithful general-`m` linear multiplier, the
chemotaxis modal remainder is exactly the divergence coefficient of the
physical general-`m` flux remainder. -/
theorem paper3ChemotaxisRemainderCoeffM_eq_fluxRemainder_generalM
    (p : CM2Params)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1))
    (hsource_lin : Summable fun n : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar (u t) n) ^ 2)
    (hflux : IntervalIntegrable (intervalFluxM p (u t) (v t)) volume 0 1)
    (hlinear : IntervalIntegrable
      (paper3LinearChemFluxProfile p uStar vStar (u t)) volume 0 1) :
    paper3ChemotaxisRemainderCoeffM
        p uStar vStar u v t k =
      -p.χ₀ * (((k : ℝ) * Real.pi) *
        intervalSineInner
          (paper3ChemFluxRemainderProfileM
            p uStar vStar (u t) (v t)) k) := by
  have hlinMode := paper3LinearChemFlux_mode_eq_growthCorrection_generalM
    p heq u t k hUcont hsource_lin
  unfold paper3ChemotaxisRemainderCoeffM
  rw [← hlinMode]
  unfold paper3ChemFluxRemainderProfileM
  rw [intervalSineInner_sub_p3 k hflux hlinear]
  unfold paper3LinearChemFluxProfile
  ring
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Along a faithful `intervalDomainM` classical solution, the exact
three-term expansion uses the resolved physical gradient split. -/
theorem solution_paper3ChemFluxRemainderProfileM_eq_threeTerms_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t) x =
      (((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m) *
          paper3SensitivityFactor p.β vStar *
            paper3LinearSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          paper3SensitivityFactor p.β vStar *
            paper3QuadraticSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
            paper3SensitivityFactor p.β vStar) *
          deriv (intervalDomainLift (v t)) x) := by
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x := by
    simpa [intervalDomainLift, hx] using
      (hsol.v_nonneg (t := t)
        (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
  rw [paper3ChemFluxRemainderProfileM_eq_eliminated
    p uStar vStar (u t) (v t) hx hv_nonneg]
  apply paper3EliminatedFluxRemainder_eq
  exact solution_lift_v_deriv_eq_signalGradientComponents_generalM
    hsol ht heq Hsplit hx
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel
open scoped Topology
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On an interior positive-time slice of a faithful `intervalDomainM`
solution, the physical chemotaxis flux remainder has the exact seven-term
Route-A derivative.  The first derivative factor is the chain-rule value
`m u^(m-1) u_x`; strict positivity of the classical slice handles arbitrary
positive real `m` without a spurious `m = 1` restriction. -/
theorem solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t))
      (paper3EliminatedFluxRemainderDerivativeValue
        (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
        ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
        (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
  let wpow : ℝ → ℝ := fun y =>
    (intervalDomainLift (u t) y) ^ p.m - uStar ^ p.m
  let z1x : ℝ → ℝ := paper3LinearSignalGradient p uStar (u t)
  let z2x : ℝ → ℝ := paper3QuadraticSignalGradient p uStar (u t)
  let q : ℝ → ℝ := fun y =>
    paper3SensitivityFactor p.β (intervalDomainLift (v t) y)
  let zx : ℝ → ℝ := fun y => z1x y + z2x y
  let three : ℝ → ℝ :=
    paper3EliminatedFluxRemainderThreeTermProfile (uStar ^ p.m)
      (paper3SensitivityFactor p.β vStar) wpow z1x z2x q zx
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).1
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).2
  have huDiff : DifferentiableAt ℝ (intervalDomainLift (u t)) x :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hvDiff : DifferentiableAt ℝ (intervalDomainLift (v t)) x :=
    (hC2v.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hu_pos : 0 < intervalDomainLift (u t) x := by
    simpa [intervalDomainLift, Set.Ioo_subset_Icc_self hx] using
      hsol.u_pos_prime
        (x := (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint))
        ht.1 ht.2
  have hpow : HasDerivAt
      (fun y => (intervalDomainLift (u t) y) ^ p.m)
      (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
        deriv (intervalDomainLift (u t)) x) x := by
    exact (Real.hasDerivAt_rpow_const
      (x := intervalDomainLift (u t) x) (p := p.m)
      (Or.inl hu_pos.ne')).comp x huDiff.hasDerivAt
  have hwpow : HasDerivAt wpow
      (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
        deriv (intervalDomainLift (u t)) x) x := by
    simpa [wpow] using hpow.sub_const (uStar ^ p.m)
  have hz1 := paper3LinearSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hlin hx
  have hz2 := paper3QuadraticSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hquad hx
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x :=
    lift_v_nonneg_Icc hsol ht.1 ht.2 x (Set.Ioo_subset_Icc_self hx)
  have hq := paper3SensitivityFactor_comp_hasDerivAt
    (beta := p.β) hvDiff.hasDerivAt (by linarith)
      (rfl : intervalDomainLift (v t) x = intervalDomainLift (v t) x)
  have hthree : HasDerivAt three
      (paper3EliminatedFluxRemainderDerivativeValue
        (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
        ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
        (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
    apply paper3EliminatedFluxRemainderThreeTermProfile_hasDerivAt
      hwpow hz1 hz2 hq (hz1.add hz2)
    all_goals rfl
  have heqOn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) y =
        three y := by
    intro y hy
    have hphys := solution_paper3ChemFluxRemainderProfileM_eq_threeTerms_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    have hgrad := solution_lift_v_deriv_eq_signalGradientComponents_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    dsimp [three, paper3EliminatedFluxRemainderThreeTermProfile,
      wpow, z1x, z2x, q, zx]
    rw [hphys, hgrad]
    ring
  have hevent :
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) =ᶠ[𝓝 x]
        three := by
    refine Filter.eventuallyEq_of_mem
      (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro y hy
    exact heqOn y hy
  exact hthree.congr_of_eventuallyEq hevent
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Modal identification of the faithful general-`m` Route-A remainder with
the cosine coefficient of its physical differentiated flux. -/
theorem paper3ChemotaxisRemainderCoeffM_eq_fluxExpansion_cosine_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (hderivInt : IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1)
    (k : ℕ) :
    paper3ChemotaxisRemainderCoeffM p uStar vStar u v t k =
      cosineCoeffs (fun x => -p.χ₀ *
        deriv (paper3ChemFluxRemainderProfileM
          p uStar vStar (u t) (v t)) x) k := by
  let g : ℝ → ℝ :=
    paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t)
  have hfluxCont : ContinuousOn (intervalFluxM p (u t) (v t))
      (Set.Icc (0 : ℝ) 1) :=
    (fluxM_contDiffOn_Icc hsol ht.1 ht.2).continuousOn
  have hlinGradCont := paper3LinearSignalGradient_continuous
    p uStar (u t) Hlin
  have hlinearCont : ContinuousOn
      (paper3LinearChemFluxProfile p uStar vStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    unfold paper3LinearChemFluxProfile
    fun_prop
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    exact hfluxCont.sub hlinearCont
  have hfluxInt : IntervalIntegrable
      (intervalFluxM p (u t) (v t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hfluxCont
  have hlinearInt : IntervalIntegrable
      (paper3LinearChemFluxProfile p uStar vStar (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinearCont
  obtain ⟨hflux0, hflux1⟩ := fluxM_endpoint_zero hsol ht.1 ht.2
  have hlin0 : paper3LinearChemFluxProfile p uStar vStar (u t) 0 = 0 := by
    simp [paper3LinearChemFluxProfile, paper3LinearSignalGradient]
  have hlin1 : paper3LinearChemFluxProfile p uStar vStar (u t) 1 = 0 := by
    simp [paper3LinearChemFluxProfile, paper3LinearSignalGradient]
  have hg0 : g 0 = 0 := by
    dsimp [g, paper3ChemFluxRemainderProfileM]
    rw [hflux0, hlin0, zero_sub]
    norm_num
  have hg1 : g 1 = 0 := by
    dsimp [g, paper3ChemFluxRemainderProfileM]
    rw [hflux1, hlin1, zero_sub]
    norm_num
  have hgd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (deriv g x) x := by
    intro x hx
    have h :=
      solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion_generalM
        hsol ht heq Hsplit Hlin Hquad hx
    exact h.congr_deriv h.deriv.symm
  have hfreq :=
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.freq_sineInner_eq_cosineCoeffs_deriv
      (g := g) (s_g := (∅ : Set ℝ)) Set.countable_empty hgCont
      (by simpa using hgd) hderivInt hg0 hg1 k
  have hchem := paper3ChemotaxisRemainderCoeffM_eq_fluxRemainder_generalM
    p heq u v t k
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    Hsplit.linear_source_sq_summable hfluxInt hlinearInt
  have hscale := cosineCoeffs_const_mul_of_intervalIntegrable
    (-p.χ₀) k hderivInt
  dsimp [g] at hfreq
  rw [hchem, hfreq, ← hscale]
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalIntegrable_congr_Ioo_generalM
    {f g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IntervalIntegrable f volume 0 1 := by
  refine hg.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) 1) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [hrestrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (heq x hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Once the linear signal laplacian is in `L²`, the exact physical
general-`m` flux remainder has an interval-integrable derivative. -/
theorem paper3ChemFluxRemainder_deriv_intervalIntegrable_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (hz1xx : MemLp (paper3LinearSignalLaplacian p uStar (u t)) 2
      (intervalMeasure 1)) :
    IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1 := by
  let z1xx : ℝ → ℝ := paper3LinearSignalLaplacian p uStar (u t)
  let c : ℝ := uStar ^ p.m * paper3SensitivityFactor p.β vStar
  let linFlux : ℝ → ℝ := paper3LinearChemFluxProfile p uStar vStar (u t)
  let fullFlux : ℝ → ℝ := intervalFluxM p (u t) (v t)
  have hfullInt : IntervalIntegrable (deriv fullFlux) volume 0 1 := by
    simpa [fullFlux] using
      deriv_fluxM_intervalIntegrable hsol ht.1 ht.2
  have hz1Int : IntervalIntegrable z1xx volume 0 1 := by
    simpa [z1xx] using
      Chemotaxis.Paper3.MemLp.intervalIntegrable_two_unit hz1xx
  have hlinModelInt : IntervalIntegrable (fun x => c * z1xx x) volume 0 1 :=
    hz1Int.const_mul c
  have hlinHas : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt linFlux (c * z1xx x) x := by
    intro x hx
    have hz := paper3LinearSignalGradient_hasDerivAt_laplacian
      p uStar (u t) Hlin hx
    have hscaled := hz.const_mul c
    change HasDerivAt
      (fun y => uStar ^ p.m * paper3SensitivityFactor p.β vStar *
        paper3LinearSignalGradient p uStar (u t) y)
      (c * z1xx x) x
    simpa [c, z1xx] using hscaled
  have hlinInt : IntervalIntegrable (deriv linFlux) volume 0 1 :=
    intervalIntegrable_congr_Ioo_generalM hlinModelInt
      (fun x hx => (hlinHas x hx).deriv)
  have hmodelInt : IntervalIntegrable
      (fun x => deriv fullFlux x - deriv linFlux x) volume 0 1 :=
    hfullInt.sub hlinInt
  apply intervalIntegrable_congr_Ioo_generalM hmodelInt
  intro x hx
  have hfullDiff : DifferentiableAt ℝ fullFlux x := by
    have hC1 := fluxM_contDiffOn_Icc hsol ht.1 ht.2
    exact (hC1.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hx)
        Set.Ioo_subset_Icc_self)
  have hrem := hfullDiff.hasDerivAt.sub (hlinHas x hx)
  have hlinDeriv := (hlinHas x hx).deriv
  rw [hlinDeriv]
  exact hrem.deriv
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Assemble the faithful general-`m` chemotaxis and logistic remainders on
one strong positive slice.  All power losses are recorded in
`flux.bounds.M`; the signal scale remains `flux.bounds.L = M`. -/
theorem exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants_generalM
    {p : CM2Params} {T t uStar vStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (C Klog : ℝ) (hC : 0 < C) (hKlog : 0 < Klog)
    (hsignal : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2)
    (hlogQuad : ∀ x ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
      |paper3LogisticReaction p x + p.a * p.α * (x - uStar)| ≤
        Klog * |x - uStar| ^ 2)
    (hM0 : 0 ≤ M)
    (hscaledM1 : paper3FluxExpansionPowerFactor p uStar * M ≤ 1)
    (hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1))
    (hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M)
    (hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M)
    (hphiInt : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1)
    (hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1)
    (hlog_meas : AEStronglyMeasurable
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (intervalMeasure 1))
    (hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M = paper3FluxExpansionPowerFactor p uStar * M ∧
        H.flux.bounds.L = M ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstantGeneralM
            p uStar vStar C Klog := by
  rcases exists_fluxExpansionL2Data_of_strong_slice_generalM
      hsol ht heq Hsplit Hlin Hquad C hC hsignal hM0 hscaledM1
        hu_near hphi_sup hwx with
    ⟨Hflux, hBM, hBL, hprofile, hz1xx, hfluxConst⟩
  have hlogPoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3IntervalLogisticRemainderProfile p uStar (u t) x| ≤
        (Klog * M) * |paper3IntervalPerturbationProfile uStar (u t) x| := by
    intro x hx
    have hq := hlogQuad (intervalDomainLift (u t) x)
      (hu_near x (Set.Ioo_subset_Icc_self hx))
    have hs := hphi_sup x (Set.Ioo_subset_Icc_self hx)
    dsimp [paper3IntervalLogisticRemainderProfile,
      paper3IntervalPerturbationProfile, paper3LogisticRemainder] at hq ⊢
    calc
      _ ≤ Klog * |intervalDomainLift (u t) x - uStar| ^ 2 := hq
      _ ≤ (Klog * M) * |intervalDomainLift (u t) x - uStar| := by
        have hnonneg : 0 ≤ |intervalDomainLift (u t) x - uStar| := abs_nonneg _
        have hprod : 0 ≤ Klog * |intervalDomainLift (u t) x - uStar| *
            (M - |intervalDomainLift (u t) x - uStar|) :=
          mul_nonneg (mul_nonneg hKlog.le hnonneg) (sub_nonneg.mpr hs)
        nlinarith
  have hlog_mem : MemLp
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) 2
      (intervalMeasure 1) :=
    memLp_two_of_pointwise_mul_Ioo
      (mul_nonneg hKlog.le hM0) hlog_meas hphi hlogPoint
  have hlog_l2_raw : intervalL2Size
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) ≤
        Klog * M * M := by
    have hmul := intervalL2Size_le_of_pointwise_mul
      (mul_nonneg hKlog.le hM0) hlog_mem hphi hlogPoint
    calc
      _ ≤ (Klog * M) * intervalL2Size
          (paper3IntervalPerturbationProfile uStar (u t)) := hmul
      _ ≤ (Klog * M) * M :=
        mul_le_mul_of_nonneg_left hphi_l2 (mul_nonneg hKlog.le hM0)
  have hP1 : 1 ≤ paper3FluxExpansionPowerFactor p uStar :=
    paper3FluxExpansionPowerFactor_one_le p uStar
  have hM_le_scaled : M ≤ paper3FluxExpansionPowerFactor p uStar * M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) hM0]
  have hlog_l2_scaled : intervalL2Size
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) ≤
        Klog * (paper3FluxExpansionPowerFactor p uStar * M) * M := by
    calc
      _ ≤ Klog * M * M := hlog_l2_raw
      _ ≤ Klog * (paper3FluxExpansionPowerFactor p uStar * M) * M := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_le_scaled hKlog.le) hM0
  have hz1xxMem : MemLp
      (paper3LinearSignalLaplacian p uStar (u t)) 2
      (intervalMeasure 1) := by
    rw [← hz1xx]
    exact Hflux.z1xx_memLp
  have hfluxDerivInt :=
    paper3ChemFluxRemainder_deriv_intervalIntegrable_generalM
      (vStar := vStar) hsol ht Hlin hz1xxMem
  let Hfull : FullNonlinearRemainderFluxExpansionData
      (paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v t) :=
    { chi := p.χ₀
      flux := Hflux
      Klog := Klog
      logProfile := paper3IntervalLogisticRemainderProfile p uStar (u t)
      Klog_nonneg := hKlog.le
      log_memLp := hlog_mem
      log_l2 := by simpa [hBM, hBL] using hlog_l2_scaled
      coeff_eq := by
        intro n
        rw [paper3FullModeNonlinearRemainderCoeffM_eq_parts,
          paper3ChemotaxisRemainderCoeffM_eq_fluxExpansion_cosine_generalM
            hsol ht heq Hsplit Hlin Hquad hfluxDerivInt n,
          paper3LogisticRemainderCoeffM_eq_cosine
            p uStar u t n hreact hphiInt]
        rw [hprofile] }
  refine ⟨Hfull, ?_, ?_, ?_⟩
  · exact hBM
  · exact hBL
  · simp only [Hfull, FullNonlinearRemainderFluxExpansionData.toL2Data,
      FullNonlinearRemainderL2Data.quadraticConstant,
      FullNonlinearRemainderFluxExpansionData.chemConstant,
      paper3FluxExpansionFullQuadraticConstantGeneralM]
    rw [hfluxConst]
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M =
          paper3FluxExpansionPowerFactor p uStar *
            (intervalDomainX2SigmaC1Envelope sigma *
              intervalDomainX2SigmaDistance sigma uStar (u t)) ∧
        H.flux.bounds.L =
          intervalDomainX2SigmaC1Envelope sigma *
            intervalDomainX2SigmaDistance sigma uStar (u t) ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstantGeneralM p uStar vStar
            (paper3UniformSignalStrongConstant p uStar heq.u_pos)
            (paper3UniformLogisticTaylorConstant p heq) := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let Cenv := intervalDomainX2SigmaC1Envelope sigma
  let P := paper3FluxExpansionPowerFactor p uStar
  let M := Cenv * d
  have hNemRad : d ≤ intervalDomainX2SigmaLocalNemytskiiRadius
      sigma uStar := by
    exact hsmall.trans (min_le_left _ _)
  have henv := Hreal.local_envelope_bounds hNemRad
  have hM0 : 0 ≤ M := by simpa [M, Cenv, d] using henv.1
  have hM1 : M ≤ 1 := by simpa [M, Cenv, d] using henv.2.1
  have hvalue : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ M := by
    simpa [M, Cenv, d] using henv.2.2.1
  have hgrad : ∀ x : intervalDomainPoint,
      intervalDomain.gradNorm (fun y => u t y - uStar) x ≤ M := by
    exact henv.2.2.2
  have hscaledM1 : P * M ≤ 1 := by
    have hdsmall : d ≤ 1 / (P * Cenv) := by
      exact hsmall.trans (min_le_right _ _)
    have hP : 0 < P := lt_of_lt_of_le zero_lt_one (by
      simpa [P] using paper3FluxExpansionPowerFactor_one_le p uStar)
    have hCenv : 0 < Cenv := by
      simpa [Cenv] using intervalDomainX2SigmaC1Envelope_pos sigma
    calc
      P * M = (P * Cenv) * d := by simp [M, mul_assoc]
      _ ≤ (P * Cenv) * (1 / (P * Cenv)) :=
        mul_le_mul_of_nonneg_left hdsmall (mul_pos hP hCenv).le
      _ = 1 := by field_simp [(mul_pos hP hCenv).ne']
  have hdistPos : d ≤ intervalDomainX2SigmaPositivityRadius sigma uStar :=
    hNemRad.trans (min_le_left _ _)
  have hnearAbs : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ uStar / 2 := by
    intro x
    let Cinf := intervalDomainX2SigmaValueTrace sigma
    have hCinf : 0 ≤ Cinf := intervalDomainX2SigmaValueTrace_nonneg sigma
    have hden : 0 < 1 + Cinf := by linarith
    calc
      |u t x - uStar| ≤ Cinf * d := Hreal.value_bound x
      _ ≤ Cinf * intervalDomainX2SigmaPositivityRadius sigma uStar :=
        mul_le_mul_of_nonneg_left hdistPos hCinf
      _ = (uStar / 2) * (Cinf / (1 + Cinf)) := by
        dsimp [Cinf, intervalDomainX2SigmaPositivityRadius]
        field_simp [hden.ne']
      _ ≤ uStar / 2 := by
        have hfrac : Cinf / (1 + Cinf) ≤ 1 := by
          rw [div_le_one hden]
          linarith
        simpa using mul_le_mul_of_nonneg_left hfrac (by linarith [heq.u_pos])
  have hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2) := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    have ha := hnearAbs xp
    have hlift : intervalDomainLift (u t) x = u t xp := by
      simp [intervalDomainLift, xp, hx]
    rw [hlift]
    constructor
    · linarith [neg_le_of_abs_le ha]
    · linarith [le_of_abs_le ha]
  have hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    simpa [paper3IntervalPerturbationProfile, intervalDomainLift, xp, hx]
      using hvalue xp
  have hphiCont : ContinuousOn
      (paper3IntervalPerturbationProfile uStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    have huCont : ContinuousOn (intervalDomainLift (u t))
        (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    exact huCont.sub continuousOn_const
  have hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont
  have hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M :=
    intervalL2Size_le_of_pointwise_abs_bound hM0 hphi
      (fun x hx => hphi_sup x (Set.Ioo_subset_Icc_self hx))
  have hphiInt : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hphiCont
  have hreactCont : ContinuousOn
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      (Set.Icc (0 : ℝ) 1) := by
    have huC2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have huCont := huC2.continuousOn
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift (u t) x ≠ 0 := by
      intro x hx
      simpa [intervalDomainLift, hx] using
        (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2).ne'
    unfold paper3LogisticReaction
    exact huCont.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (huCont.rpow_const (fun x hx => Or.inl (hpos x hx)))))
  have hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hreactCont
  have hlogCont : ContinuousOn
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    unfold paper3IntervalLogisticRemainderProfile paper3LogisticRemainder
    exact hreactCont.add (continuousOn_const.mul hphiCont)
  have hlogLp : MemLp
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlogCont
  have hlog_meas : AEStronglyMeasurable
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (intervalMeasure 1) := hlogLp.1
  have hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
    have hg := hgrad xp
    change |deriv (intervalDomainLift (fun y => u t y - uStar)) x| ≤ M at hg
    have hevent : Filter.EventuallyEq (nhds x)
        (intervalDomainLift (fun y => u t y - uStar))
        (fun y => intervalDomainLift (u t) y - uStar) := by
      refine Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) ?_
      intro y hy
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
    rw [hevent.deriv_eq, deriv_sub_const] at hg
    exact hg
  rcases paper3SignalSourceRegularity_of_classical_slice_generalM
      hsol ht heq with ⟨⟨Hlin, Hquad⟩⟩
  let Hsplit := intervalSolutionSignalSplitData_of_classical_slice_generalM
    (p := p) (uStar := uStar) hsol ht
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hCsignal : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hsignal := paper3SignalComponents_strong_bounds_uniform
    p heq.u_pos hM0 (u t) hu_near hphi
      Hlin.profile_aestronglyMeasurable
      Hquad.profile_aestronglyMeasurable hphi_sup hphi_l2
  rcases
      exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants_generalM
        hsol ht heq Hsplit Hlin Hquad Csignal Klog hCsignal hKlog
          hsignal (paper3UniformLogisticTaylorConstant_bound p heq)
          hM0 (by simpa [P, M] using hscaledM1) hu_near hphi hphi_sup
          hphi_l2 hphiInt hreact hlog_meas hwx with
    ⟨H, hHM, hHL, hconst⟩
  exact ⟨H, by simpa [P, M, Cenv, d] using hHM,
    by simpa [M, Cenv, d] using hHL,
    by simpa [Csignal, Klog] using hconst⟩
