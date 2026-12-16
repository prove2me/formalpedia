-- Prove2me | solution 1 for Chemotaxis.Paper3.conjugateMildM_chemFlux_positiveTime_holder_explicit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:05:43.961115+00:00
-- url     : https://prove2.me/submissions/9f680bd4-70b7-40df-a48b-ff6e0edfc72d

import Definitions.hex_f2.hex_42.Def_Chemotaxis_Paper2_IntervalMildToClassical
import Definitions.hex_e8.hex_8f.Def_Chemotaxis_Paper3_IntervalDomainMExplicitPositiveTimeC1
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {theta tau : ℝ} (htheta0 : 0 < theta)
    (hthetaHalf : theta < 1 / 2) (htau : 0 < tau) :
    ∀ s ∈ Set.Icc tau D.T, ∀ a b : ℝ,
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      |chemFluxMLifted p (D.u s) a - chemFluxMLifted p (D.u s) b| ≤
        paper3ChemFluxMPositiveTimeHolderConstant
          p D.c D.M D.T theta tau * |a - b| ^ theta := by
  have htheta1 : theta < 1 := by linarith
  let Hu := conjugateMildMHolderConstant p D.M D.T theta tau
  let G := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ))
  let Hg := (2 : ℝ) ^ (1 - theta) *
      Real.sqrt (∑' k : ℕ,
        (Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverGradHolderWeight
          p theta k) ^ 2) * (2 * (p.ν * D.M ^ p.γ))
  let Lm := powerLip p.m D.c D.M
  let A := D.M ^ p.m
  have hHu_pack := conjugateMildM_positiveTime_holder_bound
    D hu₀ hu₀_meas htheta0 htheta1 htau
  have hHu : 0 ≤ Hu := by simpa [Hu] using hHu_pack.1
  have hu_holder := hHu_pack.2
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)))
  have hHg : 0 ≤ Hg := by
    dsimp [Hg]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)))
  have hcM : D.c ≤ D.M := D.floor_le_bound
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm D.hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg D.hM.le _
  intro s hs a b ha hb
  have hs0 : 0 < s := lt_of_lt_of_le htau hs.1
  have hUcont : ContinuousOn (intervalDomainLift (D.u s))
      (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
        (intervalDomainLift (D.u s)) = D.u s := by
      ext ⟨y, hy⟩
      simp [Set.domRestrict, intervalDomainLift, hy]
    rw [heq]
    exact D.hcont s hs0 hs.2
  have hlb : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ intervalDomainLift (D.u s) y := by
    intro y hy
    exact (by simpa [intervalDomainLift, hy] using
      D.hc.le.trans (D.hfloor s hs0 hs.2 ⟨y, hy⟩))
  have hub : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (D.u s) y ≤ D.M := by
    intro y hy
    have h := D.hbound s hs0 hs.2 ⟨y, hy⟩
    simpa [intervalDomainLift, hy] using (abs_le.mp h).2
  have hstrip : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (D.u s) y ∈ Set.Icc D.c D.M := by
    intro y hy
    exact ⟨by simpa [intervalDomainLift, hy] using
        D.hfloor s hs0 hs.2 ⟨y, hy⟩,
      hub y hy⟩
  have hg_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |resolverGradReal p (D.u s) y| ≤ G := by
    intro y hy
    dsimp [G]
    exact Chemotaxis.IntervalResolverWeakBounds.resolverGrad_sup_le_of_bounded
      p hUcont hlb hub hy
  have hR_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ intervalDomainLift
        (Chemotaxis.PDE.intervalNeumannResolverR p (D.u s)) y := by
    intro y hy
    have h := Chemotaxis.IntervalMildToClassical.mildChemical_nonneg
      (T := D.T) p (u := D.u)
        (fun t ht htT x => D.hc.le.trans (D.hfloor t ht htT x))
        D.hcont hs0 hs.2 ⟨y, hy⟩
    simpa [Chemotaxis.IntervalMildToClassical.mildChemicalConcentration,
      intervalDomainLift, hy] using h
  have hu_holder_lift : ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |intervalDomainLift (D.u s) x - intervalDomainLift (D.u s) y| ≤
        Hu * |x - y| ^ theta := by
    intro x y hx hy
    simpa [Hu, intervalDomainLift, hx, hy] using
      hu_holder s hs ⟨x, hx⟩ ⟨y, hy⟩
  have hg_holder : ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |resolverGradReal p (D.u s) x - resolverGradReal p (D.u s) y| ≤
        Hg * |x - y| ^ theta := by
    intro x y hx hy
    dsimp [Hg]
    exact Chemotaxis.IntervalResolverWeakBounds.resolverGradReal_holder_Icc_of_bounded_smallTheta
      p htheta0 hthetaHalf hUcont hlb hub hx hy
  have hR_holder : ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |intervalDomainLift
          (Chemotaxis.PDE.intervalNeumannResolverR p (D.u s)) x -
        intervalDomainLift
          (Chemotaxis.PDE.intervalNeumannResolverR p (D.u s)) y| ≤
        G * |x - y| ^ theta := by
    intro x y hx hy
    dsimp [G]
    exact Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverR_lift_holder_Icc_of_bounded
      p htheta0 htheta1.le hUcont hlb hub hx hy
  have hmass :
      |intervalDomainLift (D.u s) a ^ p.m -
          intervalDomainLift (D.u s) b ^ p.m| ≤
        (Lm * Hu) * |a - b| ^ theta := by
    have hp := rpow_lipschitz_on_pos_Icc p.hm D.hc
      (hstrip a ha) (hstrip b hb)
    calc
      _ ≤ Lm * |intervalDomainLift (D.u s) a -
          intervalDomainLift (D.u s) b| := by (exact hp)
      _ ≤ Lm * (Hu * |a - b| ^ theta) :=
        mul_le_mul_of_nonneg_left (hu_holder_lift a b ha hb) hLm
      _ = (Lm * Hu) * |a - b| ^ theta := by ring
  have hmass_b : |intervalDomainLift (D.u s) b ^ p.m| ≤ A := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hlb b hb) _)]
    dsimp [A]
    exact Real.rpow_le_rpow (hlb b hb) (hub b hb) p.hm.le
  have hd : 0 ≤ |a - b| ^ theta := Real.rpow_nonneg (abs_nonneg _) _
  unfold paper3ChemFluxMPositiveTimeHolderConstant
  dsimp only
  exact chemFlux_div_lipschitz_with_massLip p.hβ hmass_b
    (hg_bound a ha) (hg_bound b hb) (hR_nonneg a ha) (hR_nonneg b hb)
    hmass (hg_holder a b ha hb) (hR_holder a b ha hb)
    hA hG (mul_nonneg hLm hHu) hHg hG hd
