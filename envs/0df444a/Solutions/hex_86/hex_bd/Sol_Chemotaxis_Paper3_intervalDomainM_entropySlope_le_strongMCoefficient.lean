-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_entropySlope_le_strongMCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:31.440137+00:00
-- url     : https://prove2.me/submissions/82ba9ac7-c695-4919-86ba-675d82f4de36

import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_e1.hex_57.Def_Chemotaxis_Paper3_IntervalDomainMEntropyStrongDissipation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_05.hex_cc.Thm_Chemotaxis_Paper3_Lemma_A_6_direct
import Theorems.hex_42.hex_be.Thm_Chemotaxis_Paper3_intervalDomainM_entropyDiffusionChemotaxis_young
import Theorems.hex_39.hex_49.Thm_Chemotaxis_Paper3_intervalDomainM_entropyTimeTerm_eq_lp_split
import Theorems.hex_df.hex_10.Thm_Chemotaxis_Paper3_interval_entropyElliptic_gradient_estimate

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma betaTilde_nonneg (beta : ℝ) :
    0 ≤ betaTilde beta := by
  unfold betaTilde
  exact positivePart_nonneg _
lemma PowerDifferenceInequality.apply
    {C alpha gamma uStar u : ℝ}
    (h : PowerDifferenceInequality C alpha gamma uStar)
    (hu : 0 < u) :
    (u ^ gamma - uStar ^ gamma) ^ 2 ≤
      C * uStar ^ (2 * gamma - alpha - 1) *
        ((u - uStar) * (u ^ alpha - uStar ^ alpha)) :=
  h u hu
lemma Lemma_A_6.apply
    {alpha gamma uStar u : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1)
    (huStar : 0 < uStar) (hu : 0 < u) :
    (u ^ gamma - uStar ^ gamma) ^ 2 ≤
      CAlphaGamma alpha gamma * uStar ^ (2 * gamma - alpha - 1) *
        ((u - uStar) * (u ^ alpha - uStar ^ alpha)) :=
  (Chemotaxis.Paper3.Lemma_A_6_direct halpha hgamma hrel huStar).apply hu
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- The Neumann endpoint contribution vanishes when `f` genuinely satisfies the
Neumann boundary condition (one-sided derivative `0` at both endpoints). -/
theorem intervalDomain_neumannBoundaryTerm_eq_zero
    (test f : intervalDomain.Point → ℝ)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomainNeumannBoundaryTerm test f = 0 := by
  unfold intervalDomainNeumannBoundaryTerm
  rw [hNeuR, hNeuL]
  ring
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end

section
open MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
/-- **Genuine spatial Neumann integration by parts** discharging the `hIBP`
frontier.  Given the `C²`-up-to-boundary regularity of the lifted interval
functions (right-derivatives in the interior, continuity of `lift test` and of
`deriv (lift f)` on `[0,1]`, interval-integrable derivatives) and the boundary
identification of `deriv (lift f)` at the endpoints with the genuine one-sided
`intervalDomainNormalDeriv`, the spatial integration-by-parts identity holds:

  `∫₀¹ test·Δf = intervalDomainNeumannBoundaryTerm test f − ∫₀¹ test'·f'`. -/
theorem intervalDomain_spatial_integrationByParts_identity
    (test f : intervalDomain.Point → ℝ)
    (htest_cont : ContinuousOn (intervalDomainLift test) (Set.Icc 0 1))
    (hf1_cont : ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc 0 1))
    (htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (intervalDomainLift test)
        (deriv (intervalDomainLift test) x) (Set.Ioi x) x)
    (hf_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift f))
        (deriv (deriv (intervalDomainLift f)) x) (Set.Ioi x) x)
    (htest1_int :
      IntervalIntegrable (deriv (intervalDomainLift test)) volume 0 1)
    (hf2_int :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1)
    (hbdryR :
      deriv (intervalDomainLift f) 1 =
        intervalDomain.normalDeriv f intervalDomainRightEndpoint)
    (hbdryL :
      deriv (intervalDomainLift f) 0 =
        intervalDomain.normalDeriv f intervalDomainLeftEndpoint) :
    intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
      intervalDomainNeumannBoundaryTerm test f -
        intervalDomainDerivativePairIntegral test f := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le h01
  -- Mathlib integration by parts (right-derivative form).
  have hIBP :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := intervalDomainLift test) (v := deriv (intervalDomainLift f))
      (u' := deriv (intervalDomainLift test))
      (v' := deriv (deriv (intervalDomainLift f)))
      (a := 0) (b := 1)
      (by rw [huIcc]; exact htest_cont)
      (by rw [huIcc]; exact hf1_cont)
      (by rw [min_eq_left h01, max_eq_right h01]; exact htest_deriv)
      (by rw [min_eq_left h01, max_eq_right h01]; exact hf_deriv2)
      htest1_int hf2_int
  -- LHS bridge: the domain integral of `test·Δf` is the parametric integral.
  have hLHS :
      intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift test y * deriv (deriv (intervalDomainLift f)) y := by
    change intervalDomainIntegral (fun x => test x * intervalDomainLaplacian f x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := huIcc ▸ hy
    simp only [intervalDomainLift, intervalDomainLaplacian, dif_pos hy']
  -- Boundary bridge: the IBP boundary term is `intervalDomainNeumannBoundaryTerm`.
  have e1 : intervalDomainLift test 1 = test intervalDomainRightEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have e0 : intervalDomainLift test 0 = test intervalDomainLeftEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hbdry :
      intervalDomainLift test 1 * deriv (intervalDomainLift f) 1 -
          intervalDomainLift test 0 * deriv (intervalDomainLift f) 0 =
        intervalDomainNeumannBoundaryTerm test f := by
    unfold intervalDomainNeumannBoundaryTerm
    rw [hbdryR, hbdryL, e1, e0]
  -- Pair bridge: the remaining integral is the derivative-pair dissipation.
  have hPair :
      (∫ x in (0 : ℝ)..1,
          deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x) =
        intervalDomainDerivativePairIntegral test f := rfl
  rw [hLHS, hIBP, hbdry, hPair]
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- The lift of a pointwise product is the product of the lifts (everywhere on
`ℝ`). -/
theorem intervalDomainLift_mul (f g : intervalDomain.Point → ℝ) (y : ℝ) :
    intervalDomainLift (fun x => f x * g x) y
      = intervalDomainLift f y * intervalDomainLift g y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
theorem intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn
    {f : intervalDomain.Point → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (intervalDomainLift (fun x => intervalDomain.laplacian f x))
      volume 0 1 := by
  have hderiv2 :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hf
  refine hderiv2.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by
      ext y
      simp
    rw [ae_iff, heq]
    exact Real.volume_singleton
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le zero_le_one] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  simp only [intervalDomainLift, hyIcc, dif_pos]
  change deriv (fun y => deriv (intervalDomainLift f) y) y =
    intervalDomainLaplacian f ⟨y, hyIcc⟩
  rfl
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
theorem diffusionTest_lift_eq_on_Icc
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2) *
        intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
theorem diffusionTest_contDiffOn_two
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2)) (Set.Icc 0 1) :=
    hCu.rpow_const_of_ne hne
  exact (hpow.mul hCu).congr (diffusionTest_lift_eq_on_Icc hsol ht0 htT)
theorem lift_lp_diffusion_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomain.laplacian (u t) x)) volume 0 1 := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hlap := intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn hCu
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.laplacian (u t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x => intervalDomain.laplacian (u t) x) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hlap.continuousOn_mul htest
theorem lift_chemDivM_intervalIntegrable
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)))
      volume 0 1 := by
  have hderiv := deriv_fluxM_intervalIntegrable hsol ht0 htT
  refine hderiv.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  exact Filter.Eventually.of_forall fun y hy => by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    simp only [intervalDomainLift, hyIcc, dif_pos]
    rfl
theorem lift_lp_chemotaxisM_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x)) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hchem := lift_chemDivM_intervalIntegrable hsol ht0 htT
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomainChemotaxisDivM p (u t) (v t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hchem.continuousOn_mul htest
theorem lift_reaction_continuousOn
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow := hCu.continuousOn.rpow_const
    (p := p.α) (fun y hy => Or.inl (hne y hy))
  have hca : ContinuousOn (fun _ : ℝ => p.a) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcb : ContinuousOn (fun _ : ℝ => p.b) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcomp : ContinuousOn
      (fun y => intervalDomainLift (u t) y *
        (p.a - p.b * (intervalDomainLift (u t) y) ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn.mul (hca.sub (hcb.mul hpow))
  refine hcomp.congr ?_
  intro y hy
  simp [intervalDomainLift, hy]
theorem lift_lp_logistic_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          (u t x * (p.a - p.b * (u t x) ^ p.α)))) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hreact : IntervalIntegrable
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α))) volume 0 1 :=
    (lift_reaction_continuousOn hsol ht0 htT).intervalIntegrable
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x =>
          u t x * (p.a - p.b * (u t x) ^ p.α)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hreact.continuousOn_mul htest
theorem pdeIntegral
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
      intervalDomainLpDiffusionIntegral pExp u t -
        p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          intervalDomainLpLogisticIntegral p pExp u t := by
  classical
  have hA := lift_lp_diffusion_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hB := lift_lp_chemotaxisM_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hC := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hAB := hA.sub (hB.const_mul p.χ₀)
  let A : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x * intervalDomain.laplacian (u t) x)
  let B : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      intervalDomainChemotaxisDivM p (u t) (v t) x)
  let C : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      (u t x * (p.a - p.b * (u t x) ^ p.α)))
  have hcomb : (∫ y in (0 : ℝ)..1, A y - p.χ₀ * B y + C y) =
      (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
        ∫ y in (0 : ℝ)..1, C y := by
    rw [intervalIntegral.integral_add hAB hC,
      intervalIntegral.integral_sub hA (hB.const_mul p.χ₀),
      intervalIntegral.integral_const_mul]
  unfold intervalDomainLpDiffusionIntegral lpChemotaxisIntegralM
    intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm pExp u t) y) =
    (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
      ∫ y in (0 : ℝ)..1, C y
  rw [← hcomb]
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne1] with y hyne hy
  rw [Set.uIoc_of_le zero_le_one] at hy
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hy.1, lt_of_le_of_ne hy.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  have hx : (⟨y, hyIcc⟩ : intervalDomain.Point) ∈ intervalDomainM.inside := hyIoo
  have hpde := hsol.2.2.2.2.1 t ⟨y, hyIcc⟩ ht0 htT hx
  have hpde' : intervalDomain.timeDeriv u t ⟨y, hyIcc⟩ =
      intervalDomain.laplacian (u t) ⟨y, hyIcc⟩ -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) ⟨y, hyIcc⟩ +
          u t ⟨y, hyIcc⟩ *
            (p.a - p.b * (u t ⟨y, hyIcc⟩) ^ p.α) := hpde
  have hlift : ∀ f : intervalDomain.Point → ℝ,
      intervalDomainLift f y = f ⟨y, hyIcc⟩ := by
    intro f
    simp [intervalDomainLift, hyIcc]
  simp only [hlift]
  unfold intervalDomainLpEnergyWeightedTimeTerm
  rw [hpde']
  have hupos : 0 < u t ⟨y, hyIcc⟩ := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hyIcc⟩
  simp [A, B, C, intervalDomainLift, intervalDomainLpDiffusionTest,
    hyIcc, abs_of_pos hupos]
  ring
theorem diffusion_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionIntegral pExp u t =
      intervalDomainNeumannBoundaryTerm
          (intervalDomainLpDiffusionTest pExp u t) (u t) -
        intervalDomainLpDiffusionDissipation pExp u t := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have hd0 := derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hd1 := derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  have htest_cont := htestC2.continuousOn
  have hu1_cont := deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hCu hd0 hd1
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
        (deriv (intervalDomainLift
          (intervalDomainLpDiffusionTest pExp u t)) x) (Set.Ioi x) x :=
    fun x hx => (hasDerivAt_of_contDiffOn_two_interior htestC2 hx).hasDerivWithinAt
  have hu_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift (u t)))
        (deriv (deriv (intervalDomainLift (u t))) x) (Set.Ioi x) x :=
    fun x hx =>
      (hasDerivAt_deriv_of_contDiffOn_two_interior hCu hx).hasDerivWithinAt
  have htest1_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hu2_int := intervalIntegrable_deriv_deriv_of_contDiffOn_two hCu
  have hbdryR : deriv (intervalDomainLift (u t)) 1 =
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_one (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1.symm
  have hbdryL : deriv (intervalDomainLift (u t)) 0 =
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_zero (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1.symm
  exact intervalDomain_spatial_integrationByParts_identity
    (intervalDomainLpDiffusionTest pExp u t) (u t)
    htest_cont hu1_cont htest_deriv hu_deriv2 htest1_int hu2_int hbdryR hbdryL
theorem diffusion_test_deriv_eq
    {p : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm), lt_of_le_of_ne hy.2 hy1⟩
  have hu_has : HasDerivAt (intervalDomainLift (u t))
      (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y :=
    lift_u_pos_Icc hsol ht0 htT y (Set.Ioo_subset_Icc_self hyIoo)
  have hpow0 := hu_has.rpow_const (p := pExp - 1)
    (Or.inl (ne_of_gt hu_pos))
  have hpow : HasDerivAt
      (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
      (deriv (intervalDomainLift (u t)) y * (pExp - 1) *
        (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have heq : intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
      =ᶠ[𝓝 y] fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨z, hzIcc⟩
    simp only [intervalDomainLift, hzIcc, dif_pos, intervalDomainLpDiffusionTest,
      abs_of_pos hpos]
    rw [show pExp - 1 = (pExp - 2) + 1 by ring,
      Real.rpow_add hpos, Real.rpow_one]
  have htest := hpow.congr_of_eventuallyEq heq
  rw [htest.deriv]
  ring
theorem diffusion_dissipation_eq
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionDissipation pExp u t =
      (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpDiffusionDissipation intervalDomainDerivativePairIntegral
  unfold intervalDomainLpWeightedGradientDissipation
  change (∫ y in (0 : ℝ)..1, _) = (pExp - 1) * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  rw [diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
  simp [intervalDomainLift, hy, intervalDomain, intervalDomainGradNorm, sq_abs]
  ring
theorem chemotaxis_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    -p.χ₀ * lpChemotaxisIntegralM p pExp u v t =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
  let test : ℝ → ℝ :=
    intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
  let F : ℝ → ℝ := intervalFluxM p (u t) (v t)
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have htest_cont : ContinuousOn test (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact htestC2.continuousOn
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (fluxM_contDiffOn_Icc hsol ht0 htT).continuousOn
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt test (deriv test x) x := by
    intro x hx
    exact ((htestC2.mono Set.Ioo_subset_Icc_self).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (deriv F x) x := by
    intro x hx
    exact ((fluxM_contDiffOn_Ioo hsol ht0 htT).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have htest_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hF_int := deriv_fluxM_intervalIntegrable hsol ht0 htT
  obtain ⟨hF0, hF1⟩ := fluxM_endpoint_zero hsol ht0 htT
  have hibp : (∫ y in (0 : ℝ)..1, test y * deriv F y) =
      -∫ y in (0 : ℝ)..1, deriv test y * F y :=
    intervalFluxByParts_open htest_cont hF_cont htest_deriv hF_deriv
      htest_int hF_int hF0 hF1
  have hchem : lpChemotaxisIntegralM p pExp u v t =
      ∫ y in (0 : ℝ)..1, test y * deriv F y := by
    unfold lpChemotaxisIntegralM
    change intervalDomainIntegral _ = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hdiv : intervalDomainLift
        (intervalDomainChemotaxisDivM p (u t) (v t)) y = deriv F y := by
      simp only [intervalDomainLift, hy, dif_pos]
      change deriv (fun z =>
        (intervalDomainLift (u t) z) ^ p.m * deriv (intervalDomainLift (v t)) z /
          (1 + intervalDomainLift (v t) z) ^ p.β) y = deriv F y
      rfl
    calc
      intervalDomainLift (fun x => intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x) y =
        intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
          intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y :=
        intervalDomainLift_mul _ _ y
      _ = test y * deriv F y := by rw [hdiv]
  have hcross : (∫ y in (0 : ℝ)..1, deriv test y * F y) =
      (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
    unfold lpSignedCrossIntegralM
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    rw [show deriv test y =
        (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y by
      dsimp [test]
      exact diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
    have hu := lift_u_pos_Icc hsol ht0 htT y hy
    have hpowers : (intervalDomainLift (u t) y) ^ (pExp - 2) *
        (intervalDomainLift (u t) y) ^ p.m =
          (intervalDomainLift (u t) y) ^ (pExp + p.m - 2) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    dsimp [F, intervalFluxM]
    calc
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y *
          ((intervalDomainLift (u t) y) ^ p.m *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) =
        (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp - 2) *
            (intervalDomainLift (u t) y) ^ p.m) *
          deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y /
            (1 + intervalDomainLift (v t) y) ^ p.β := by ring
      _ = (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp + p.m - 2) *
            deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) := by
        rw [hpowers]
        ring
  rw [hchem, hibp, hcross]
  ring
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- The general-`m` entropy test as a difference of two `L^p` diffusion
tests. -/
theorem chemotaxisEntropyIntegrand_eq_lp_split
    {m uStar U : ℝ} (huStar : 0 < uStar) (hU : 0 < U) :
    chemotaxisEntropyIntegrand m uStar U =
      |U| ^ ((1 : ℝ) - 2) * U -
        uStar ^ (2 * m - 1) * (|U| ^ ((2 - 2 * m) - 2) * U) := by
  rw [abs_of_pos hU]
  unfold chemotaxisEntropyIntegrand
  have h1 : U ^ ((1 : ℝ) - 2) * U = 1 := by
    rw [show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hU.ne'
  have h2 : U ^ ((2 - 2 * m) - 2) * U = U ^ (1 - 2 * m) := by
    calc
      U ^ ((2 - 2 * m) - 2) * U =
          U ^ ((2 - 2 * m) - 2) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = U ^ (((2 - 2 * m) - 2) + 1) := by rw [← Real.rpow_add hU]
      _ = U ^ (1 - 2 * m) := by
          congr 1
          ring
  have hdiv : (uStar / U) ^ (2 * m - 1) =
      uStar ^ (2 * m - 1) * U ^ (1 - 2 * m) := by
    rw [Real.div_rpow huStar.le hU.le, div_eq_mul_inv, ← Real.rpow_neg hU.le]
    congr 1
    ring_nf
  rw [h1, h2, hdiv]
/-- Pointwise general-`m` logistic comparison (paper Section 7, logistic
block): for `m ≥ 1` the entropy-tested logistic term is dominated by the
`θ = α` dissipation integrand. -/
theorem entropyLogisticPointwise_le
    {m uStar alpha U b : ℝ}
    (hm : 1 ≤ m) (huStar : 0 < uStar) (hU : 0 < U)
    (halpha : 0 ≤ alpha) (hb : 0 ≤ b) :
    chemotaxisEntropyIntegrand m uStar U *
        (U * (b * uStar ^ alpha - b * U ^ alpha)) ≤
      -b * ((U - uStar) * (U ^ alpha - uStar ^ alpha)) := by
  have hrpos : 0 < uStar / U := div_pos huStar hU
  have hq : 0 ≤ 2 * m - 2 := by linarith
  have hrU : uStar / U * U = uStar := div_mul_cancel₀ uStar hU.ne'
  have hEU : chemotaxisEntropyIntegrand m uStar U * U - (U - uStar) =
      uStar * (1 - (uStar / U) ^ (2 * m - 2)) := by
    unfold chemotaxisEntropyIntegrand
    rw [show (2 * m - 1 : ℝ) = (2 * m - 2) + 1 by ring,
      Real.rpow_add_one (ne_of_gt hrpos)]
    linear_combination (-((uStar / U) ^ (2 * m - 2))) * hrU
  have hkey' : 0 ≤
      (chemotaxisEntropyIntegrand m uStar U * U - (U - uStar)) *
        (U ^ alpha - uStar ^ alpha) := by
    rw [hEU]
    rcases le_total uStar U with hle | hle
    · have hr1 : uStar / U ≤ 1 := (div_le_one hU).mpr hle
      have hpow : (uStar / U) ^ (2 * m - 2) ≤ 1 :=
        Real.rpow_le_one hrpos.le hr1 hq
      have hS : 0 ≤ U ^ alpha - uStar ^ alpha :=
        sub_nonneg.mpr (Real.rpow_le_rpow huStar.le hle halpha)
      have hfac : 0 ≤ 1 - (uStar / U) ^ (2 * m - 2) := by linarith
      exact mul_nonneg (mul_nonneg huStar.le hfac) hS
    · have hr1 : 1 ≤ uStar / U := (one_le_div hU).mpr hle
      have hpow : 1 ≤ (uStar / U) ^ (2 * m - 2) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (2 * m - 2) := (Real.one_rpow _).symm
          _ ≤ (uStar / U) ^ (2 * m - 2) :=
            Real.rpow_le_rpow (by norm_num) hr1 hq
      have hS : U ^ alpha - uStar ^ alpha ≤ 0 :=
        sub_nonpos.mpr (Real.rpow_le_rpow hU.le hle halpha)
      have hfac : 1 - (uStar / U) ^ (2 * m - 2) ≤ 0 := by linarith
      have h1 : uStar * (1 - (uStar / U) ^ (2 * m - 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos huStar.le hfac
      exact mul_nonneg_of_nonpos_of_nonpos h1 hS
  have hgap : (U - uStar) * (U ^ alpha - uStar ^ alpha) ≤
      chemotaxisEntropyIntegrand m uStar U * U *
        (U ^ alpha - uStar ^ alpha) := by
    nlinarith [hkey']
  have hmul := mul_le_mul_of_nonneg_left hgap hb
  calc
    chemotaxisEntropyIntegrand m uStar U *
        (U * (b * uStar ^ alpha - b * U ^ alpha)) =
      -(b * (chemotaxisEntropyIntegrand m uStar U * U *
        (U ^ alpha - uStar ^ alpha))) := by ring
    _ ≤ -(b * ((U - uStar) * (U ^ alpha - uStar ^ alpha))) := by linarith
    _ = -b * ((U - uStar) * (U ^ alpha - uStar ^ alpha)) := by ring
/-- The two logistic tests are dominated by the exact theta dissipation when
the reference constant is a positive equilibrium and `m ≥ 1`. -/
theorem intervalDomainM_entropyLogistic_le
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomainLpLogisticIntegral p 1 u t -
        uStar ^ (2 * p.m - 1) *
          intervalDomainLpLogisticIntegral p (2 - 2 * p.m) u t ≤
      -p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  have haeq : p.a = p.b * uStar ^ p.α := by
    have := heq.reaction_eq_zero
    rcases mul_eq_zero.mp this with hzero | hzero
    · exact False.elim (heq.u_pos.ne' hzero)
    · exact sub_eq_zero.mp hzero
  have hOneInt :=
    Chemotaxis.Paper2.IntervalDomainM.lift_lp_logistic_intervalIntegrable
      (pExp := (1 : ℝ)) hsol ht0 htT
  have hSplitInt :=
    Chemotaxis.Paper2.IntervalDomainM.lift_lp_logistic_intervalIntegrable
      (pExp := 2 - 2 * p.m) hsol ht0 htT
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht y hy
  have hthetaCont : ContinuousOn
      (fun y => (U y - uStar) * (U y ^ p.α - uStar ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    (hUcont.sub continuousOn_const).mul
      ((hUcont.rpow_const
        (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).sub continuousOn_const)
  have hthetaInt : IntervalIntegrable
      (fun y => (U y - uStar) * (U y ^ p.α - uStar ^ p.α))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hthetaCont
  unfold intervalDomainLpLogisticIntegral chemotaxisThetaDissipation
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest 1 u t x *
          (u t x * (p.a - p.b * u t x ^ p.α))) y) -
      uStar ^ (2 * p.m - 1) * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x =>
          intervalDomainLpDiffusionTest (2 - 2 * p.m) u t x *
            (u t x * (p.a - p.b * u t x ^ p.α))) y) ≤
    -p.b * (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x =>
        (u t x - uStar) * (u t x ^ p.α - uStar ^ p.α)) y)
  have hthetaLiftCont : ContinuousOn
      (intervalDomainLift (fun x =>
        (u t x - uStar) * (u t x ^ p.α - uStar ^ p.α)))
      (Set.Icc (0 : ℝ) 1) := by
    refine hthetaCont.congr ?_
    intro y hy
    simp [intervalDomainLift, hy, U]
  have hthetaLiftInt : IntervalIntegrable
      (intervalDomainLift (fun x =>
        (u t x - uStar) * (u t x ^ p.α - uStar ^ p.α))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hthetaLiftCont
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub hOneInt
    (hSplitInt.const_mul (uStar ^ (2 * p.m - 1)))]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hOneInt.sub (hSplitInt.const_mul (uStar ^ (2 * p.m - 1))))
    (hthetaLiftInt.const_mul (-p.b)) ?_
  intro y hy
  simp only [intervalDomainLift, hy, dif_pos, intervalDomainLpDiffusionTest]
  have huPos : 0 < u t ⟨y, hy⟩ :=
    Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩
  have hfactor :
      |u t ⟨y, hy⟩| ^ ((1 : ℝ) - 2) * u t ⟨y, hy⟩ *
          (u t ⟨y, hy⟩ * (p.a - p.b * u t ⟨y, hy⟩ ^ p.α)) -
        uStar ^ (2 * p.m - 1) *
          (|u t ⟨y, hy⟩| ^ ((2 - 2 * p.m) - 2) * u t ⟨y, hy⟩ *
            (u t ⟨y, hy⟩ * (p.a - p.b * u t ⟨y, hy⟩ ^ p.α))) =
      chemotaxisEntropyIntegrand p.m uStar (u t ⟨y, hy⟩) *
        (u t ⟨y, hy⟩ * (p.a - p.b * u t ⟨y, hy⟩ ^ p.α)) := by
    rw [chemotaxisEntropyIntegrand_eq_lp_split heq.u_pos huPos]
    ring
  rw [hfactor, haeq]
  exact entropyLogisticPointwise_le hm heq.u_pos huPos p.hα.le p.hb
/-- Exact general-`m` entropy-production inequality on one positive classical
slice of the faithful equation: the paper's (7.2)–(7.4) with the logistic
block already reduced to `θ = α` dissipation. -/
theorem intervalDomainM_entropySlope_le_of_classical
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
      -((2 * p.m - 1) * uStar ^ (2 * p.m - 1)) *
          intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t +
        p.χ₀ * ((2 * p.m - 1) * uStar ^ (2 * p.m - 1)) *
          Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
            p (2 - 2 * p.m) u v t -
        p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  have htime := intervalDomainM_entropyTimeTerm_eq_lp_split
    hsol ht0 htT heq.u_pos
  have hneuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      Chemotaxis.Paper2.IntervalDomainM.rightEndpoint_mem_boundaryM).1
  have hneuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      Chemotaxis.Paper2.IntervalDomainM.leftEndpoint_mem_boundaryM).1
  have hq_eq : ∀ q : ℝ,
      intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm q u t) =
        -((q - 1) * intervalDomainLpWeightedGradientDissipation q u t) +
          p.χ₀ * (q - 1) *
            Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM p q u v t +
          intervalDomainLpLogisticIntegral p q u t := by
    intro q
    have hpde := Chemotaxis.Paper2.IntervalDomainM.pdeIntegral
      (pExp := q) hsol ht0 htT
    have hdiff := Chemotaxis.Paper2.IntervalDomainM.diffusion_ibp
      (pExp := q) hsol ht0 htT
    have hdiss := Chemotaxis.Paper2.IntervalDomainM.diffusion_dissipation_eq
      (pExp := q) hsol ht0 htT
    have hchem := Chemotaxis.Paper2.IntervalDomainM.chemotaxis_ibp
      (pExp := q) hsol ht0 htT
    have hbdry : intervalDomainNeumannBoundaryTerm
        (intervalDomainLpDiffusionTest q u t) (u t) = 0 :=
      intervalDomain_neumannBoundaryTerm_eq_zero _ _ hneuR hneuL
    rw [hpde, hdiff, hbdry, hdiss]
    linear_combination hchem
  have h1 := hq_eq 1
  have hS := hq_eq (2 - 2 * p.m)
  have hlog := intervalDomainM_entropyLogistic_le hm hsol ht0 htT heq
  calc
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) =
        intervalDomain.integral
            (intervalDomainLpEnergyWeightedTimeTerm 1 u t) -
          uStar ^ (2 * p.m - 1) * intervalDomain.integral
            (intervalDomainLpEnergyWeightedTimeTerm (2 - 2 * p.m) u t) := htime
    _ = -((2 * p.m - 1) * uStar ^ (2 * p.m - 1)) *
            intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t +
          p.χ₀ * ((2 * p.m - 1) * uStar ^ (2 * p.m - 1)) *
            Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
              p (2 - 2 * p.m) u v t +
          (intervalDomainLpLogisticIntegral p 1 u t -
            uStar ^ (2 * p.m - 1) *
              intervalDomainLpLogisticIntegral p (2 - 2 * p.m) u t) := by
        rw [h1, hS]
        ring
    _ ≤ -((2 * p.m - 1) * uStar ^ (2 * p.m - 1)) *
            intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t +
          p.χ₀ * ((2 * p.m - 1) * uStar ^ (2 * p.m - 1)) *
            Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
              p (2 - 2 * p.m) u v t -
          p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
        linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
namespace Chemotaxis.Paper3
noncomputable section
/-- The weighted elliptic gradient estimate for one positive classical slice
of the faithful interval equation. -/
theorem intervalDomain_entropyElliptic_gradient_estimate_of_classical
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    (1 + betaTilde p.β * vStar) *
        (∫ x in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) x) ^ 2 *
            (1 + intervalDomainLift (v t) x) ^ (-2 * p.β)) ≤
      p.ν ^ 2 / (4 * p.μ) *
        (∫ x in (0 : ℝ)..1,
          (intervalDomainLift (u t) x ^ p.γ - uStar ^ p.γ) ^ 2) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht x hx
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      Chemotaxis.Paper2.IntervalDomainM.deriv_v_continuousOn_Icc hsol ht0 htT
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    simpa [V, intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomain.Point)) ht0 htT
  have hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
    intro x hx
    simpa [V, U] using
      Chemotaxis.Paper2.IntervalDomainM.v_xx_eq_reaction_lift
        hsol ht0 htT hx.1 hx.2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  simpa [U, V] using
    interval_entropyElliptic_gradient_estimate
      p.hμ p.hν p.hβ p.hγ heq.u_pos heq.v_nonneg
      hUcont hUpos hV2 hdVcont hVnonneg hVxx hNeu0 hNeu1
      heq.elliptic_relation
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- Integrated Paper 3 Lemma A.6 on one positive classical slice. -/
theorem intervalDomain_powerDifference_integral_le_theta
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (huStar : 0 < uStar)
    (hrel : 2 * p.γ ≤ p.α + 1) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2) ≤
      CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
        chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht y hy
  have hleftCont : ContinuousOn
      (fun y => (U y ^ p.γ - uStar ^ p.γ) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    ((hUcont.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).sub continuousOn_const).pow 2
  have hthetaCont : ContinuousOn
      (fun y => (U y - uStar) * (U y ^ p.α - uStar ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    (hUcont.sub continuousOn_const).mul
      ((hUcont.rpow_const
        (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).sub continuousOn_const)
  have hleftInt : IntervalIntegrable
      (fun y => (U y ^ p.γ - uStar ^ p.γ) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hleftCont
  have hthetaInt : IntervalIntegrable
      (fun y => CAlphaGamma p.α p.γ *
        uStar ^ (2 * p.γ - p.α - 1) *
          ((U y - uStar) * (U y ^ p.α - uStar ^ p.α))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul hthetaCont
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hleftInt hthetaInt
    (fun y hy => Lemma_A_6.apply p.hα p.hγ hrel huStar (hUpos y hy))
  have hthetaLift :
      intervalDomainIntegral (fun x =>
          (u t x - uStar) * (u t x ^ p.α - uStar ^ p.α)) =
        ∫ y in (0 : ℝ)..1,
          (U y - uStar) * (U y ^ p.α - uStar ^ p.α) := by
    unfold intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp only [intervalDomainLift, hy, ↓reduceDIte, U]
  unfold chemotaxisThetaDissipation
  change _ ≤ CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
    intervalDomainIntegral _
  calc
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2) ≤
        CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
          (∫ y in (0 : ℝ)..1,
            (U y - uStar) * (U y ^ p.α - uStar ^ p.α)) := by
      rw [← intervalIntegral.integral_const_mul]
      simpa [mul_assoc] using hmono
    _ = CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
          intervalDomainIntegral (fun x =>
            (u t x - uStar) * (u t x ^ p.α - uStar ^ p.α)) := by
      rw [hthetaLift]
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem solution
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
      -strongMEntropyCoefficient p uStar vStar *
        chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  set c : ℝ := (2 * p.m - 1) * uStar ^ (2 * p.m - 1) with hcdef
  have hc : 0 ≤ c := by
    have h2m : (0 : ℝ) < 2 * p.m - 1 := by linarith
    exact mul_nonneg h2m.le (Real.rpow_pos_of_pos heq.u_pos _).le
  have hid := intervalDomainM_entropySlope_le_of_classical
    hm hsol ht0 htT heq
  have hyoung := intervalDomainM_entropyDiffusionChemotaxis_young
    (c := c) hc hsol ht0 htT
  have hell := intervalDomain_entropyElliptic_gradient_estimate_of_classical
    hsol ht0 htT heq
  have hpower := intervalDomain_powerDifference_integral_le_theta
    hsol ht0 htT heq.u_pos hrel
  have hfactor : 0 < 1 + betaTilde p.β * vStar := by
    have := mul_nonneg (betaTilde_nonneg p.β) heq.v_nonneg
    linarith
  have hscale : 0 ≤ p.χ₀ ^ 2 * c / 4 := by
    exact div_nonneg (mul_nonneg (sq_nonneg _) hc) (by norm_num)
  have hell' :
      p.χ₀ ^ 2 * c / 4 *
          (∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2 *
              (1 + intervalDomainLift (v t) y) ^ (-2 * p.β)) ≤
        p.χ₀ ^ 2 * c / 4 *
          (p.ν ^ 2 / (4 * p.μ *
              (1 + betaTilde p.β * vStar)) *
            (∫ y in (0 : ℝ)..1,
              (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2)) := by
    have hrearrange :
        (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2 *
            (1 + intervalDomainLift (v t) y) ^ (-2 * p.β)) ≤
          p.ν ^ 2 / (4 * p.μ *
              (1 + betaTilde p.β * vStar)) *
            (∫ y in (0 : ℝ)..1,
              (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2) := by
      have hcoeff : p.ν ^ 2 /
              (4 * p.μ * (1 + betaTilde p.β * vStar)) *
            (∫ y in (0 : ℝ)..1,
              (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2) =
          (p.ν ^ 2 / (4 * p.μ) *
            (∫ y in (0 : ℝ)..1,
              (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2)) /
            (1 + betaTilde p.β * vStar) := by
        field_simp [p.hμ.ne', hfactor.ne']
      rw [hcoeff]
      apply (le_div_iff₀ hfactor).2
      simpa only [mul_comm] using hell
    exact mul_le_mul_of_nonneg_left hrearrange hscale
  have hpowerScale : 0 ≤
      p.χ₀ ^ 2 * c / 4 *
        (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar))) := by
    have hden : 0 < 4 * p.μ * (1 + betaTilde p.β * vStar) := by
      exact mul_pos (mul_pos (by norm_num) p.hμ) hfactor
    exact mul_nonneg hscale (div_nonneg (sq_nonneg _) hden.le)
  calc
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
        -c * intervalDomainLpWeightedGradientDissipation (2 - 2 * p.m) u t +
          p.χ₀ * c *
            Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
              p (2 - 2 * p.m) u v t -
          p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      rw [hcdef]
      exact hid
    _ ≤ p.χ₀ ^ 2 * c / 4 *
          (∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2 *
              (1 + intervalDomainLift (v t) y) ^ (-2 * p.β)) -
        p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      linarith
    _ ≤ p.χ₀ ^ 2 * c / 4 *
          (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar)) *
            (∫ y in (0 : ℝ)..1,
              (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2)) -
        p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      linarith
    _ ≤ p.χ₀ ^ 2 * c / 4 *
          (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar)) *
            (CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
              chemotaxisThetaDissipation intervalDomain uStar p.α (u t))) -
        p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      apply sub_le_sub_right
      calc
        p.χ₀ ^ 2 * c / 4 *
              (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar)) *
                (∫ y in (0 : ℝ)..1,
                  (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2)) =
            (p.χ₀ ^ 2 * c / 4 *
              (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar)))) *
              (∫ y in (0 : ℝ)..1,
                (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2) := by ring
        _ ≤ (p.χ₀ ^ 2 * c / 4 *
              (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar)))) *
              (CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
                chemotaxisThetaDissipation intervalDomain uStar p.α (u t)) :=
          mul_le_mul_of_nonneg_left hpower hpowerScale
        _ = p.χ₀ ^ 2 * c / 4 *
              (p.ν ^ 2 / (4 * p.μ * (1 + betaTilde p.β * vStar)) *
                (CAlphaGamma p.α p.γ * uStar ^ (2 * p.γ - p.α - 1) *
                  chemotaxisThetaDissipation intervalDomain uStar p.α (u t))) := by
          ring
    _ = -strongMEntropyCoefficient p uStar vStar *
        chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      have huPow :
          uStar ^ (2 * p.m - 1) * uStar ^ (2 * p.γ - p.α - 1) =
            uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) := by
        rw [← Real.rpow_add heq.u_pos]
        congr 1
        ring
      unfold strongMEntropyCoefficient
      rw [hcdef, ← huPow]
      field_simp [p.hμ.ne', hfactor.ne']
      ring
