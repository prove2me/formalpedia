-- Prove2me | solution 1 for Chemotaxis.Paper2.conjugateMildM_chemHessian_decomposition_after
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:18:17.294797+00:00
-- url     : https://prove2.me/submissions/7dfbf146-cb7e-4629-a041-1b76d3e849c2

import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_81.hex_03.Def_Chemotaxis_PDE_Interval_IntervalResolverSpatialC2
import Definitions.hex_4b.hex_6b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildClosedSpatial
import Definitions.hex_86.hex_da.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildJointTimeDerivativeInterior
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
import Theorems.hex_89.hex_4d.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_Icc

set_option maxSynthPendingDepth 3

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
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointIntervalFullSemigroupOperator_congr_on_Ioo_from_bdcf17761b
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
end Chemotaxis.Paper2
end
end

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a t x : ℝ} (ha : 0 < a) (hat : a < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (t - s)
          (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) z) y) x) +
      ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s)
          (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) z) y) x =
    ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (D.u s)) z) y) x := by
  let Qc : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D
  let L : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a
  let A : ℝ → ℝ := fun s => deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let AO : ℝ → ℝ := fun s => deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (t - s) (Qc s) z) y) x
  let AL : ℝ → ℝ := fun s => deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (t - s) (L s) z) y) x
  have ht : 0 < t := ha.trans hat
  have hActualInt : IntervalIntegrable A volume 0 t := by
    simpa [A] using
      (conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_Icc
        D hu₀_bound hu₀_meas ht htT.le hx)
  have hActualOld : IntervalIntegrable A volume 0 a :=
    hActualInt.mono_set (by
      rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le ht.le]
      exact Set.Icc_subset_Icc le_rfl hat.le)
  have hActualLate : IntervalIntegrable A volume a t :=
    hActualInt.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht.le]
      exact Set.Icc_subset_Icc ha.le le_rfl)
  have hOldEq : (∫ s in (0 : ℝ)..a, AO s) = ∫ s in (0 : ℝ)..a, A s := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le ha.le]
    filter_upwards with s hs
    have hsT : s ≤ D.T := hs.2.trans (hat.le.trans htT.le)
    have hQeq : Qc s = chemFluxMLifted p (D.u s) := by
      funext y
      simp [Qc, _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b, hs.1, hsT]
    dsimp [AO, A]
    rw [hQeq]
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
      change _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s = fun _ : ℝ => 0
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hsa]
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
    filter_upwards [hne] with s hst_ne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
    have hs0 : 0 < s := ha.trans hs.1
    have hsT : s ≤ D.T := (hst.trans htT).le
    have hlag : 0 < t - s := sub_pos.mpr hst
    have hLrep : Set.EqOn (L s)
        (conjugateMildMChemDivJointRep p D.u s) (Set.Icc (0 : ℝ) 1) := by
      intro z hz
      change _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s z = _
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b,
        if_pos ⟨hs.1, hst.trans htT⟩, constExtend_eq_lift_on_Icc hz]
      simp [intervalDomainLift, hz]
    have hspace :
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (L s) z) =
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) := by
      funext z
      have hSLrep :=
        Chemotaxis.Paper2.intervalFullSemigroupOperator_congr_on_Icc
          (t := t - s) hLrep z
      have hrawrep := _root_.Chemotaxis.Paper2.jointIntervalFullSemigroupOperator_congr_on_Ioo_from_bdcf17761b
        (fun w hw => deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas hs0 hsT hw) (t - s) z
      have hIBP := conjugateMildM_intervalConjugateKernelOperator_eq_semigroup_fluxDeriv
        D hu₀_bound hu₀_meas hs0 hsT hlag (x := z)
      exact hSLrep.trans (hrawrep.symm.trans hIBP.symm)
    dsimp [A, AL]
    rw [hspace]
  have hALlate : IntervalIntegrable AL volume a t :=
    hActualLate.congr_ae hALeq
  have hLateEq : (∫ s in (0 : ℝ)..t, AL s) = ∫ s in a..t, A s := by
    rw [(intervalIntegral.integral_add_adjacent_intervals hALearly hALlate).symm]
    have hzero : (∫ s in (0 : ℝ)..a, AL s) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le ha.le] at hs
          have hsa : ¬ a < s := not_lt_of_ge hs.2
          have hLs : L s = fun _ : ℝ => 0 := by
            change _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s = fun _ : ℝ => 0
            funext y
            simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hsa]
          dsimp [AL]
          rw [hLs]
          simp [intervalFullSemigroupOperator]
        _ = 0 := by simp
    rw [hzero, zero_add]
    apply intervalIntegral.integral_congr_ae
    rw [← ae_restrict_iff' measurableSet_uIoc]
    exact hALeq.symm
  have hActualSplit :
      (∫ s in (0 : ℝ)..a, A s) + ∫ s in a..t, A s =
        ∫ s in (0 : ℝ)..t, A s :=
    intervalIntegral.integral_add_adjacent_intervals hActualOld hActualLate
  change (∫ s in (0 : ℝ)..a, AO s) + ∫ s in (0 : ℝ)..t, AL s =
    ∫ s in (0 : ℝ)..t, A s
  rw [hOldEq, hLateEq]
  exact hActualSplit
