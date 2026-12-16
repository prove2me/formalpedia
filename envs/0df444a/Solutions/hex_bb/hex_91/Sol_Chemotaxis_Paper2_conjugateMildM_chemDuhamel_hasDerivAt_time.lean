-- Prove2me | solution 1 for Chemotaxis.Paper2.conjugateMildM_chemDuhamel_hasDerivAt_time
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:17:54.351132+00:00
-- url     : https://prove2.me/submissions/46638927-73de-4542-ac3c-6a76d010fb9d

import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_81.hex_03.Def_Chemotaxis_PDE_Interval_IntervalResolverSpatialC2
import Definitions.hex_4b.hex_6b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildClosedSpatial
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_cd.hex_08.Thm_Chemotaxis_Paper2_conjugateFixedOldHistory_hasDerivAt
import Theorems.hex_d9.hex_2d.Thm_Chemotaxis_Paper2_conjugateMildMChemDivJointRep_jointContinuousOn
import Theorems.hex_6d.hex_81.Thm_Chemotaxis_Paper2_intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder

set_option maxSynthPendingDepth 3

section
open Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity on `(0,T) × [0,1]` gives a uniform-in-space time trace at
every strict positive target time. -/
theorem jointContinuousOn_Ioo_prod_Icc_tendstoUniformlyOn
    {F : ℝ → ℝ → ℝ} {T t : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    TendstoUniformlyOn F (F t) (𝓝 t) (Set.Icc (0 : ℝ) 1) := by
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith [ht.1]
  have hat : a < t := by
    dsimp [a]
    linarith [ht.1]
  have htb : t < b := by
    dsimp [b]
    linarith [ht.2]
  have hbT : b < T := by
    dsimp [b]
    linarith [ht.2]
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    obtain ⟨hs, hx⟩ := Set.mem_prod.mp hq
    exact Set.mem_prod.mpr
      ⟨⟨ha.trans_le hs.1, hs.2.trans_lt hbT⟩, hx⟩
  have hcompact : IsCompact
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcompact.uniformContinuousOn_of_continuous (hF.mono hsub)
  have htrace : TendstoUniformlyOn F (F t)
      (𝓝[Set.Icc a b] t) (Set.Icc (0 : ℝ) 1) :=
    huc.tendstoUniformlyOn ⟨hat.le, htb.le⟩
  have hwindow : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
  have hnhds : 𝓝[Set.Icc a b] t = 𝓝 t :=
    nhdsWithin_eq_nhds.mpr hwindow
  simpa [hnhds] using htrace
end Chemotaxis.Paper2
end
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverSpatialC2
noncomputable section
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **`ContDiffOn` on `[0,1]`** for the resolver cosine series, the `Icc`-restricted
form of `resolverR_contDiff_two`. -/
theorem resolverR_contDiffOn_Icc
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) :
    ContDiffOn ℝ 2
      (fun x : ℝ => ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) :=
  (resolverR_contDiff_two hdecay).contDiffOn
end
end Chemotaxis.IntervalResolverSpatialC2
end

section
open Chemotaxis.FullKernelCosineExpansion
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst weightedHeatHessConst_nonneg
  cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalNeumannHeatSemigroup neumannHeat_Linf_to_Ctheta gradSmoothingConst
  gradSmoothingConst_nonneg)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The full Neumann semigroup only sees source values on `[0,1]`. -/
theorem intervalFullSemigroupOperator_congr_on_Icc {t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  refine MeasureTheory.integral_congr_ae ?_
  rw [Chemotaxis.IntervalDomain.intervalMeasure]
  refine (MeasureTheory.ae_restrict_iff' (by
    simp [Chemotaxis.IntervalDomain.intervalSet])).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Chemotaxis.IntervalDomain.intervalSet] using hy
  simp [hfg y hyIcc]
end Chemotaxis.Paper2
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A fixed conjugate Duhamel history ending strictly before the target time
can be differentiated without any spatial derivative or positive-time bound
on the source.  Only the original flux itself is required to be jointly
measurable, slice-continuous/integrable, and uniformly bounded. -/
theorem intervalConjugateDuhamel_fixedHistory_hasDerivAt_time
    {a t CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t) (hCQ : 0 ≤ CQ)
    {Q : ℝ → ℝ → ℝ}
    (hQmeas : Measurable (Function.uncurry Q))
    (hQcont : ∀ s, Continuous (Q s))
    (hQint : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQbound : ∀ s y, |Q s y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => ∫ s in (0 : ℝ)..a,
        intervalConjugateKernelOperator (r - s) (Q s) x)
      (∫ s in (0 : ℝ)..a, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s) (Q s) z) y) x)
      t := by
  simpa [conjugateOldValueIntegrand, conjugateOldHessIntegrand] using
    conjugateFixedOldHistory_hasDerivAt
      ha0 hat hCQ hQmeas hQcont hQint hQbound hx
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_continuousOn_Icc_of_pos_slice
  chemFluxMLifted_continuous_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive slice, the faithful conjugate operator is the Neumann
semigroup applied to the actual weak spatial derivative of the chemotaxis
flux. -/
theorem conjugateMildM_intervalConjugateKernelOperator_eq_semigroup_fluxDeriv
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {s r x : ℝ} (hs : 0 < s) (hsT : s ≤ D.T) (hr : 0 < r) :
    intervalConjugateKernelOperator r (chemFluxMLifted p (D.u s)) x =
      intervalFullSemigroupOperator r (deriv (chemFluxMLifted p (D.u s))) x := by
  have hcM : D.c ≤ D.M := by
    let x0 : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact (D.hfloor s hs hsT x0).trans
      ((le_abs_self _).trans (D.hbound s hs hsT x0))
  have hQcont : Continuous (chemFluxMLifted p (D.u s)) :=
    chemFluxMLifted_continuous_of_pos_slice p D.hc hcM
      (D.hbound s hs hsT) (D.hfloor s hs hsT) (D.hcont s hs hsT)
  exact
    Chemotaxis.Paper2.IntervalConjugateKernelIBP.intervalConjugateKernelOperator_eq_semigroup_deriv
        hr hQcont.continuousOn
        (fun y hy =>
          (conjugateMildM_chemFlux_differentiableAt_interior
            D hu₀ hu₀_meas hs hsT hy).hasDerivAt)
        (conjugateMildM_chemFlux_deriv_intervalIntegrable
          D hu₀ hu₀_meas hs hsT)
        (chemFluxMLifted_endpoint_zero p (D.u s))
        (chemFluxMLifted_endpoint_one p (D.u s))
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On the physical closed interval, the zero-extended elliptic resolver agrees
with its global cosine-series representative. -/
theorem intervalDomainLift_resolverR_eq_cosineSeries_on_Icc
    (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    Set.EqOn
      (intervalDomainLift (intervalNeumannResolverR p u))
      (fun x : ℝ ↦ ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  simp only [intervalDomainLift, dif_pos hx,
    Chemotaxis.IntervalResolverGradientTransfer.resolverR_apply_eq, cosineMode]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice chemFluxMLifted_continuousOn_Icc_of_pos_slice
  chemFluxMLifted_continuous_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The second spatial derivative integrand of the actual chemotaxis
Duhamel leg is integrable in time at each interior spatial point. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x)
      volume 0 t :=
  (conjugateMildM_chemDuhamel_deriv_hasDerivAt_and_secondDeriv_intervalIntegrable_interior
    D hu₀ hu₀_meas ht htT hx).1
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial C2 regularity and the ordinary endpoint derivative package
for the elliptically coupled chemical concentration.  The genuine boundary
content is supplied separately by `conjugateMildM_coupledChemical_neumannLimits`;
the two ordinary endpoint values use the repository's zero-extension
convention. -/
theorem conjugateMildM_coupledChemical_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
        (intervalDomainLift (coupledChemicalConcentration p D.u t))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0 := by
  change ContDiffOn ℝ 2
        (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 0 = 0 ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 1 = 0
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  refine ⟨(resolverR_contDiffOn_Icc hdecay).congr
      (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)),
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainChemotaxisDivM intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverGradHolderWeight
  intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
  resolverGradReal_holder_Icc_of_bounded_smallTheta)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the whole physical closed interval, the ordinary derivative of the
actual coupled resolver value agrees with the weak resolver-gradient series.
The interior is the weak continuous-source derivative bridge; at the two
endpoints both sides are zero. -/
theorem conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) x =
      resolverGradReal p (D.u t) x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀_bound hu₀_meas ht htT).2.1, resolverGradReal_zero]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · subst x
      rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
        D hu₀_bound hu₀_meas ht htT).2.2, resolverGradReal_one]
    · have hUcont : ContinuousOn (intervalDomainLift (D.u t))
          (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
            (intervalDomainLift (D.u t)) = D.u t := by
          ext ⟨z, hz⟩
          simp [Set.domRestrict, intervalDomainLift, hz]
        rw [heq]
        exact D.hcont t ht htT
      have hraw :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont ⟨hx0, hx1⟩
      simpa [coupledChemicalConcentration] using hraw.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At every positive-time interior point, the representative is exactly the
ordinary derivative of the actual weak chemotaxis flux. -/
theorem deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (chemFluxMLifted p (D.u t)) x =
      conjugateMildMChemDivJointRep p D.u t x := by
  have hcomponents := conjugateMildM_chemFlux_deriv_eq_components
    D hu₀_bound hu₀_meas ht htT hx
  dsimp only at hcomponents
  rw [hcomponents,
    conjugateMildM_resolverGrad_deriv_eq_physical D ht htT hx]
  have hvx := conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hx)
  rw [← hvx]
  simp only [conjugateMildMChemDivJointRep, coupledChemicalConcentration]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity gives the spatially uniform time trace required by the
generic Duhamel differentiation theorem at every strict target time. -/
theorem conjugateMildMChemDivJointRep_uniformTrace
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T) :
    TendstoUniformlyOn (conjugateMildMChemDivJointRep p D.u)
      (conjugateMildMChemDivJointRep p D.u t) (𝓝 t)
      (Set.Icc (0 : ℝ) 1) :=
  jointContinuousOn_Ioo_prod_Icc_tendstoUniformlyOn
    (conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas) ⟨ht, htT⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive-time late strip, the representative has exactly the
interior spatial Holder control consumed by the generic Duhamel theorem.  No
uniform bound as the lower cutoff tends to zero is asserted. -/
theorem conjugateMildMChemDivJointRep_positiveTime_holder_uniform
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ eta H : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ H ∧
      ∀ t, τ ≤ t → t ≤ D.T →
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
          |conjugateMildMChemDivJointRep p D.u t x -
            conjugateMildMChemDivJointRep p D.u t y| ≤
              H * |x - y| ^ eta := by
  obtain ⟨eta, H, heta0, heta1, hH, hholder⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas hτ
  refine ⟨eta, H, heta0, heta1, hH, ?_⟩
  intro t hτt htT x hx y hy
  have ht : 0 < t := hτ.trans_le hτt
  rw [← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hx,
    ← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hy]
  exact hholder t hτt htT x hx y hy
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainConstExtend intervalDomainLift intervalDomainPoint intervalMeasure
  constExtend_continuous constExtend_eq_lift_on_Icc)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 def chemFluxBoundConst_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) : ℝ :=
  D.M ^ p.m * (Real.sqrt (∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * D.M ^ p.γ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemFluxBoundConst_nonneg_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    0 ≤ _root_.Chemotaxis.Paper2.chemFluxBoundConst_from_64f421ba54 D := by
  unfold _root_.Chemotaxis.Paper2.chemFluxBoundConst_from_64f421ba54
  exact mul_nonneg (Real.rpow_nonneg D.hM.le _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 def chemFluxWindowCutoff_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) : ℝ → ℝ → ℝ :=
  fun s y =>
    if 0 < s ∧ s ≤ D.T then chemFluxMLifted p (D.u s) y else 0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemFluxWindowCutoff_measurable_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54 D)) := by
  have hbase := chemFluxMLifted_uncurry_measurable
    (p := p) (u := D.u) D.hmeas
  unfold _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54
  refine Measurable.ite ?_ hbase measurable_const
  exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
    ((isClosed_Iic.preimage continuous_fst).measurableSet)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemFluxWindowCutoff_bound_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |_root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54 D s y| ≤ _root_.Chemotaxis.Paper2.chemFluxBoundConst_from_64f421ba54 D := by
  intro s y
  unfold _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54
  split_ifs with hs
  · exact chemFluxMLifted_abs_le_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2) y
  · simpa using _root_.Chemotaxis.Paper2.chemFluxBoundConst_nonneg_from_64f421ba54 D
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemFluxWindowCutoff_continuous_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54 D s) := by
  intro s
  unfold _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54
  split_ifs with hs
  · exact chemFluxMLifted_continuous_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2)
  · exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemFluxWindowCutoff_integrable_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54 D s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.chemFluxWindowCutoff_continuous_from_64f421ba54 D s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann semigroup is insensitive to changing a source at the two
spatial endpoints. -/
 theorem intervalFullSemigroupOperator_congr_on_Ioo_from_64f421ba54
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioo (0 : ℝ) 1))
    (r x : ℝ) :
    intervalFullSemigroupOperator r f x =
      intervalFullSemigroupOperator r g x := by
  unfold intervalFullSemigroupOperator
  apply MeasureTheory.integral_congr_ae
  have hmem : ∀ᵐ y : ℝ ∂(intervalMeasure 1),
      y ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_eq_eq_singleton]
      exact Real.volume_singleton
    have hne1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_eq_eq_singleton]
      exact Real.volume_singleton
    filter_upwards [hne0, hne1] with y hy0 hy1 hy
    exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0),
      lt_of_le_of_ne hy.2 hy1⟩
  filter_upwards [hmem] with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem constExtend_eq_apply_unitClip_from_64f421ba54
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Constant spatial extension of the continuous physical `Q_x`
representative, used only after the strictly positive cutoff `a`. -/
 def chemDivLateConstCutoff_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) (a : ℝ) : ℝ → ℝ → ℝ :=
  fun s y =>
    if a < s ∧ s < D.T then
      intervalDomainConstExtend
        (fun x : intervalDomainPoint =>
          conjugateMildMChemDivJointRep p D.u s x.1) y
    else 0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemDivLateConstCutoff_measurable_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a)) := by
  let A : Set (ℝ × ℝ) := {q | a < q.1 ∧ q.1 < D.T}
  let R : ℝ × ℝ → ℝ := fun q =>
    conjugateMildMChemDivJointRep p D.u q.1 (unitClip q.2).1
  have hmap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hR : ContinuousOn R A := by
    apply (conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas).comp hmap.continuousOn
    intro q hq
    exact Set.mem_prod.mpr
      ⟨⟨ha.trans_lt hq.1, hq.2⟩, (unitClip q.2).2⟩
  have hA : MeasurableSet A :=
    ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isOpen_Iio.preimage continuous_fst).measurableSet)
  have hpiece : Function.uncurry (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a) =
      A.piecewise R (fun _ => 0) := by
    funext q
    by_cases hq : q ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hq]
      have hq' : a < q.1 ∧ q.1 < D.T := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = _
      rw [if_pos hq', _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_64f421ba54]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
      have hq' : ¬ (a < q.1 ∧ q.1 < D.T) := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = 0
      rw [if_neg hq']
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise hR continuousOn_const hA
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemDivLateConstCutoff_continuous_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s) := by
  intro s
  by_cases hs : a < s ∧ s < D.T
  · rw [show _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s =
        intervalDomainConstExtend
          (fun x : intervalDomainPoint =>
            conjugateMildMChemDivJointRep p D.u s x.1) by
      funext y
      simp [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, hs]]
    apply constExtend_continuous
    have hslice : ContinuousOn
        (fun x : intervalDomainPoint =>
          conjugateMildMChemDivJointRep p D.u s x.1) Set.univ := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_subtype_val).continuousOn
      intro x _hx
      exact Set.mem_prod.mpr ⟨⟨ha.trans_lt hs.1, hs.2⟩, x.2⟩
    simpa only [continuousOn_univ] using hslice
  · rw [show _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s = fun _ : ℝ => 0 by
      funext y
      simp [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, hs]]
    exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemDivLateConstCutoff_integrable_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_continuous_from_64f421ba54
    D hu₀_bound hu₀_meas ha s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemDivLateConstCutoff_bounded_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s y, |_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s y| ≤ C := by
  obtain ⟨C, hC, hraw⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_uniformBound
      D hu₀_bound hu₀_meas ha
  refine ⟨C, hC, ?_⟩
  intro s y
  by_cases hs : a < s ∧ s < D.T
  · rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, if_pos hs, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_64f421ba54]
    let R : ℝ → ℝ := conjugateMildMChemDivJointRep p D.u s
    have hRcont : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_id).continuousOn
      intro z hz
      exact Set.mem_prod.mpr ⟨⟨ha.trans hs.1, hs.2⟩, hz⟩
    have hRIoo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, |R z| ≤ C := by
      intro z hz
      rw [show R z = deriv (chemFluxMLifted p (D.u s)) z by
        symm
        exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas (ha.trans hs.1) hs.2.le hz]
      exact hraw s hs.1.le hs.2.le z hz
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num)
    have hzcl : (unitClip y).1 ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [hcl]
      exact (unitClip y).2
    exact le_on_closure (s := Set.Ioo (0 : ℝ) 1)
      (f := fun z => |R z|) (g := fun _ => C) hRIoo
      (by simpa [hcl] using hRcont.abs) continuousOn_const hzcl
  · rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, if_neg hs, abs_zero]
    exact hC
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemDivLateConstCutoff_uniformTrace_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a t : ℝ} (hat : a < t) (ht : 0 < t) (htT : t < D.T) :
    TendstoUniformlyOn (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a)
      (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a t) (nhds t) (Set.Icc (0 : ℝ) 1) := by
  have hactual := conjugateMildMChemDivJointRep_uniformTrace
    D hu₀_bound hu₀_meas ht htT
  have hevent : ∀ᶠ s in nhds t,
      Set.EqOn (conjugateMildMChemDivJointRep p D.u s)
        (_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s) (Set.Icc (0 : ℝ) 1) := by
    filter_upwards [Ioo_mem_nhds hat htT] with s hs x hx
    have hcut : _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s x =
        conjugateMildMChemDivJointRep p D.u s x := by
      have hs' : a < s ∧ s < D.T := hs
      change (if a < s ∧ s < D.T then
        intervalDomainConstExtend
          (fun z : intervalDomainPoint =>
            conjugateMildMChemDivJointRep p D.u s z.1) x else 0) = _
      rw [if_pos hs', constExtend_eq_lift_on_Icc hx]
      simp [intervalDomainLift, hx]
    exact hcut.symm
  have hleft := hactual.congr hevent
  apply hleft.congr_right
  intro x hx
  have hcut : _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a t x =
      conjugateMildMChemDivJointRep p D.u t x := by
    change (if a < t ∧ t < D.T then
      intervalDomainConstExtend
        (fun z : intervalDomainPoint =>
          conjugateMildMChemDivJointRep p D.u t z.1) x else 0) = _
    rw [if_pos ⟨hat, htT⟩, constExtend_eq_lift_on_Icc hx]
    simp [intervalDomainLift, hx]
  exact hcut.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem chemDivLateConstCutoff_holder_from_64f421ba54
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a t eta H : ℝ} (ha : 0 < a) (hat2 : a < t / 2) (htT : t < D.T)
    (hholder : ∀ s, a ≤ s → s ≤ D.T →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        |conjugateMildMChemDivJointRep p D.u s x -
          conjugateMildMChemDivJointRep p D.u s y| ≤
            H * |x - y| ^ eta) :
    ∀ s, t / 2 < s → s < t →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        |_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s x -
          _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s y| ≤ H * |x - y| ^ eta := by
  have _ := hu₀_bound
  have _ := hu₀_meas
  have _ := ha
  intro s hts hst x hx y hy
  have has : a < s := hat2.trans hts
  have hsT : s < D.T := hst.trans htT
  have hcutx : _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s x =
      conjugateMildMChemDivJointRep p D.u s x := by
    rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, if_pos ⟨has, hsT⟩,
      constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hx)]
    simp [intervalDomainLift, Set.Ioo_subset_Icc_self hx]
  have hcuty : _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s y =
      conjugateMildMChemDivJointRep p D.u s y := by
    rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, if_pos ⟨has, hsT⟩,
      constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hy)]
    simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
  rw [hcutx, hcuty]
  exact hholder s has.le hsT.le x hx y hy
end Chemotaxis.Paper2
end
end

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainConstExtend intervalDomainLift intervalDomainPoint intervalMeasure
  constExtend_continuous constExtend_eq_lift_on_Icc)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound) in

theorem solution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x) +
        deriv (chemFluxMLifted p (D.u t)) x) t := by
  let a : ℝ := t / 4
  let Qc : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54 D
  let L : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hat2 : a < t / 2 := by dsimp [a]; linarith
  have haT : a ≤ D.T := (hat.le.trans htT.le)
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hQc_meas : Measurable (Function.uncurry Qc) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_measurable_from_64f421ba54 D
  have hQc_cont : ∀ s, Continuous (Qc s) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_continuous_from_64f421ba54 D
  have hQc_int : ∀ s, Integrable (Qc s) (intervalMeasure 1) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_integrable_from_64f421ba54 D
  have hQc_bound : ∀ s y, |Qc s y| ≤ _root_.Chemotaxis.Paper2.chemFluxBoundConst_from_64f421ba54 D := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_bound_from_64f421ba54 D
  have hOldBase := intervalConjugateDuhamel_fixedHistory_hasDerivAt_time
    (a := a) (t := t) ha.le hat (_root_.Chemotaxis.Paper2.chemFluxBoundConst_nonneg_from_64f421ba54 D)
      hQc_meas hQc_cont hQc_int hQc_bound hxIcc
  have hOldEvent :
      (fun tau : ℝ => ∫ s in (0 : ℝ)..a,
        intervalConjugateKernelOperator (tau - s) (Qc s) x) =ᶠ[nhds t]
      (fun tau : ℝ => ∫ s in (0 : ℝ)..a,
        intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x) := by
    apply Filter.Eventually.of_forall
    intro tau
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le ha.le]
    filter_upwards with s hs
    have hsT : s ≤ D.T := hs.2.trans haT
    have hQeq : Qc s = chemFluxMLifted p (D.u s) := by
      funext y
      simp [Qc, _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54, hs.1, hsT]
    rw [hQeq]
  have hOld := hOldBase.congr_of_eventuallyEq hOldEvent.symm
  have hIold :
      (∫ s in (0 : ℝ)..a, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s) (Qc s) z) y) x) =
      ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le ha.le]
    filter_upwards with s hs
    have hsT : s ≤ D.T := hs.2.trans haT
    have hQeq : Qc s = chemFluxMLifted p (D.u s) := by
      funext y
      simp [Qc, _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54, hs.1, hsT]
    rw [hQeq]
  rw [hIold] at hOld
  obtain ⟨eta, H, heta0, heta1, hH, hrepHolder⟩ :=
    conjugateMildMChemDivJointRep_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas ha
  obtain ⟨C, hC, hLbound⟩ :=
    _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_bounded_from_64f421ba54 D hu₀_bound hu₀_meas ha
  have hLmeas : Measurable (Function.uncurry L) := by
    simpa [L] using _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_measurable_from_64f421ba54
      D hu₀_bound hu₀_meas ha.le
  have hLcont : ∀ s, Continuous (L s) := by
    simpa [L] using _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_continuous_from_64f421ba54
      D hu₀_bound hu₀_meas ha.le
  have hLint : ∀ s, Integrable (L s) (intervalMeasure 1) := by
    simpa [L] using _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_integrable_from_64f421ba54
      D hu₀_bound hu₀_meas ha.le
  have hLtrace : TendstoUniformlyOn L (L t) (nhds t)
      (Set.Icc (0 : ℝ) 1) := by
    simpa [L] using _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_uniformTrace_from_64f421ba54
      D hu₀_bound hu₀_meas hat ht htT
  have hLholder : ∀ s, t / 2 < s → s < t →
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        |L s z - L s w| ≤ H * |z - w| ^ eta := by
    simpa [L] using _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_holder_from_64f421ba54
      D hu₀_bound hu₀_meas ha hat2 htT hrepHolder
  have hLateBase := intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder
    ht heta0 heta1 hC hH hLmeas hLcont hLint hLbound hLtrace hLholder hxIcc
  have hLateEvent :
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s) (L s) x) =ᶠ[nhds t]
      (fun tau : ℝ => ∫ s in a..tau,
        intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x) := by
    filter_upwards [Ioo_mem_nhds hat htT] with tau htau
    have htau0 : 0 < tau := ha.trans htau.1
    have hV :=
      Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
        htau0 hLmeas hC hLbound x
    have hV0a := hV.mono_set (by
      rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le htau0.le]
      exact Set.Icc_subset_Icc le_rfl htau.1.le)
    have hVa := hV.mono_set (by
      rw [Set.uIcc_of_le htau.1.le, Set.uIcc_of_le htau0.le]
      exact Set.Icc_subset_Icc ha.le le_rfl)
    rw [(intervalIntegral.integral_add_adjacent_intervals hV0a hVa).symm]
    have hzero : (∫ s in (0 : ℝ)..a,
        intervalFullSemigroupOperator (tau - s) (L s) x) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le ha.le] at hs
          have hsa : ¬ a < s := not_lt_of_ge hs.2
          have hLs : L s = fun _ : ℝ => 0 := by
            change _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s = fun _ : ℝ => 0
            funext y
            simp [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, hsa]
          change intervalFullSemigroupOperator (tau - s) (L s) x = 0
          rw [hLs]
          simp [intervalFullSemigroupOperator]
        _ = 0 := by simp
    rw [hzero, zero_add]
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le htau.1.le]
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ tau := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_eq_eq_singleton]
      exact Real.volume_singleton
    filter_upwards [hne] with s hstau hs
    have hst : s < tau := lt_of_le_of_ne hs.2 hstau
    have hs0 : 0 < s := ha.trans hs.1
    have hsT : s ≤ D.T := (hst.trans htau.2).le
    have hlag : 0 < tau - s := sub_pos.mpr hst
    have hLrep : Set.EqOn (L s)
        (conjugateMildMChemDivJointRep p D.u s) (Set.Icc (0 : ℝ) 1) := by
      intro z hz
      change _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s z = _
      rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, if_pos ⟨hs.1, hst.trans htau.2⟩,
        constExtend_eq_lift_on_Icc hz]
      simp [intervalDomainLift, hz]
    have hSLrep :=
      Chemotaxis.Paper2.intervalFullSemigroupOperator_congr_on_Icc
        (t := tau - s) hLrep x
    have hrawrep := _root_.Chemotaxis.Paper2.intervalFullSemigroupOperator_congr_on_Ioo_from_64f421ba54
      (fun z hz => deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
        D hu₀_bound hu₀_meas hs0 hsT hz) (tau - s) x
    have hIBP := conjugateMildM_intervalConjugateKernelOperator_eq_semigroup_fluxDeriv
      D hu₀_bound hu₀_meas hs0 hsT hlag (x := x)
    exact hSLrep.trans (hrawrep.symm.trans hIBP.symm)
  have hLate := hLateBase.congr_of_eventuallyEq hLateEvent.symm
  have hActualInt :=
    conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_interior
      D hu₀_bound hu₀_meas ht htT.le hx
  let A : ℝ → ℝ := fun s => deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let AL : ℝ → ℝ := fun s => deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (t - s) (L s) z) y) x
  have hActualInt' : IntervalIntegrable A volume 0 t := by
    simpa [A] using hActualInt
  have hActualOld : IntervalIntegrable A volume 0 a :=
    hActualInt'.mono_set (by
      rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le ht.le]
      exact Set.Icc_subset_Icc le_rfl hat.le)
  have hActualLate : IntervalIntegrable A volume a t :=
    hActualInt'.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht.le]
      exact Set.Icc_subset_Icc ha.le le_rfl)
  have hALearly : IntervalIntegrable AL volume 0 a := by
    have hzeroInt : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 a :=
      intervalIntegrable_const
    refine hzeroInt.congr_ae ?_
    rw [Set.uIoc_of_le ha.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro s hs
    symm
    have hsa : ¬ a < s := not_lt_of_ge hs.2
    have hLs : L s = fun _ : ℝ => 0 := by
      change _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s = fun _ : ℝ => 0
      funext y
      simp [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, hsa]
    dsimp [AL]
    rw [hLs]
    simp [intervalFullSemigroupOperator]
  have hALeq : A =ᵐ[volume.restrict (Set.uIoc a t)] AL := by
    rw [Set.uIoc_of_le hat.le]
    change ∀ᵐ s ∂volume.restrict (Set.Ioc a t), A s = AL s
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_eq_eq_singleton]
      exact Real.volume_singleton
    filter_upwards [hne] with s hst hs
    have hst' : s < t := lt_of_le_of_ne hs.2 hst
    have hs0 : 0 < s := ha.trans hs.1
    have hsT : s ≤ D.T := (hst'.trans htT).le
    have hlag : 0 < t - s := sub_pos.mpr hst'
    have hLrep : Set.EqOn (L s)
        (conjugateMildMChemDivJointRep p D.u s) (Set.Icc (0 : ℝ) 1) := by
      intro z hz
      change _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s z = _
      rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54,
        if_pos ⟨hs.1, hst'.trans htT⟩, constExtend_eq_lift_on_Icc hz]
      simp [intervalDomainLift, hz]
    have hspace :
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (L s) z) =
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) := by
      funext z
      have hSLrep :=
        Chemotaxis.Paper2.intervalFullSemigroupOperator_congr_on_Icc
          (t := t - s) hLrep z
      have hrawrep := _root_.Chemotaxis.Paper2.intervalFullSemigroupOperator_congr_on_Ioo_from_64f421ba54
        (fun w hw => deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas hs0 hsT hw) (t - s) z
      have hIBP := conjugateMildM_intervalConjugateKernelOperator_eq_semigroup_fluxDeriv
        D hu₀_bound hu₀_meas hs0 hsT hlag (x := z)
      exact hSLrep.trans (hrawrep.symm.trans hIBP.symm)
    dsimp [A, AL]
    rw [hspace]
  have hALlate : IntervalIntegrable AL volume a t :=
    hActualLate.congr_ae hALeq
  have hILate : (∫ s in (0 : ℝ)..t, AL s) = ∫ s in a..t, A s := by
    rw [(intervalIntegral.integral_add_adjacent_intervals hALearly hALlate).symm]
    have hzero : (∫ s in (0 : ℝ)..a, AL s) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le ha.le] at hs
          have hsa : ¬ a < s := not_lt_of_ge hs.2
          have hLs : L s = fun _ : ℝ => 0 := by
            change _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a s = fun _ : ℝ => 0
            funext y
            simp [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, hsa]
          dsimp [AL]
          rw [hLs]
          simp [intervalFullSemigroupOperator]
        _ = 0 := by simp
    rw [hzero, zero_add]
    apply intervalIntegral.integral_congr_ae
    rw [← ae_restrict_iff' measurableSet_uIoc]
    exact hALeq.symm
  have hTrace : L t x = deriv (chemFluxMLifted p (D.u t)) x := by
    change _root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54 D a t x = _
    rw [_root_.Chemotaxis.Paper2.chemDivLateConstCutoff_from_64f421ba54, if_pos ⟨hat, htT⟩,
      constExtend_eq_lift_on_Icc hxIcc]
    simpa [intervalDomainLift, hxIcc] using
      (deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
        D hu₀_bound hu₀_meas ht htT.le hx).symm
  change HasDerivAt _ ((∫ s in (0 : ℝ)..t, AL s) + L t x) t at hLate
  rw [hILate, hTrace] at hLate
  have hsum := hOld.add hLate
  have hsplitH :
      (∫ s in (0 : ℝ)..a, A s) + ∫ s in a..t, A s =
        ∫ s in (0 : ℝ)..t, A s :=
    intervalIntegral.integral_add_adjacent_intervals hActualOld hActualLate
  have hderivSum :
      ((∫ s in (0 : ℝ)..a, A s) +
        ((∫ s in a..t, A s) + deriv (chemFluxMLifted p (D.u t)) x)) =
      (∫ s in (0 : ℝ)..t, A s) + deriv (chemFluxMLifted p (D.u t)) x := by
    rw [← hsplitH]
    ring
  change HasDerivAt _
    ((∫ s in (0 : ℝ)..a, A s) +
      ((∫ s in a..t, A s) + deriv (chemFluxMLifted p (D.u t)) x)) t at hsum
  rw [hderivSum] at hsum
  have hsumEvent :
      (fun tau : ℝ =>
        (∫ s in (0 : ℝ)..a, intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x) +
        ∫ s in a..tau, intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x) =ᶠ[nhds t]
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x) := by
    filter_upwards [Ioo_mem_nhds hat htT] with tau htau
    have htau0 : 0 < tau := ha.trans htau.1
    have hwhole_cut :=
      conjugateDuhamel_intervalIntegrable_of_measurable_bound
        htau0 (_root_.Chemotaxis.Paper2.chemFluxBoundConst_nonneg_from_64f421ba54 D) hQc_meas hQc_int hQc_bound (x := x)
    have hwhole : IntervalIntegrable
        (fun s : ℝ => intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x) volume 0 tau := by
      refine IntervalIntegrable.congr ?_ hwhole_cut
      intro s hs
      rw [Set.uIoc_of_le htau0.le] at hs
      have hsT : s ≤ D.T := hs.2.trans htau.2.le
      have hQeq : Qc s = chemFluxMLifted p (D.u s) := by
        funext y
        simp [Qc, _root_.Chemotaxis.Paper2.chemFluxWindowCutoff_from_64f421ba54, hs.1, hsT]
      change intervalConjugateKernelOperator (tau - s) (Qc s) x =
        intervalConjugateKernelOperator (tau - s) (chemFluxMLifted p (D.u s)) x
      rw [hQeq]
    have hleft := hwhole.mono_set (by
      rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le htau0.le]
      exact Set.Icc_subset_Icc le_rfl htau.1.le)
    have hright := hwhole.mono_set (by
      rw [Set.uIcc_of_le htau.1.le, Set.uIcc_of_le htau0.le]
      exact Set.Icc_subset_Icc ha.le le_rfl)
    exact intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hfinal := hsum.congr_of_eventuallyEq hsumEvent.symm
  simpa [A] using hfinal
