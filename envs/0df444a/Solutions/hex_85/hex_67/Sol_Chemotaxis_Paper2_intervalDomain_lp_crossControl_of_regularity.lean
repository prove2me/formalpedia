-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_lp_crossControl_of_regularity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:36.049228+00:00
-- url     : https://prove2.me/submissions/c226a6e1-6ce5-44ae-90f2-29dbba521888

import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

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
open Chemotaxis.IntervalResolverGradientTransfer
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
theorem intervalDomain_solution_lift_u_pos
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < intervalDomainLift (u t) y := by
  have hval :
      intervalDomainLift (u t) y = u t ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hval]
  exact hsol.u_pos_prime ht0 htT
theorem intervalDomainLpDiffusionTest_lift_eq_on_Icc
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y =>
        (intervalDomainLift (u t) y) ^ (pExp - 2) *
          intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) ht0 htT
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
theorem intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.rpow_const_of_ne hne
  have hprod : ContDiffOn ℝ 2
      (fun y =>
        (intervalDomainLift (u t) y) ^ (pExp - 2) *
          intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) :=
    hpow.mul hCu
  exact hprod.congr
    (intervalDomainLpDiffusionTest_lift_eq_on_Icc hsol ht0 htT)
theorem intervalDomain_lp_diffusion_test_deriv_eq
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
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
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm),
      lt_of_le_of_ne hy.2 hy1⟩
  have hu_has :
      HasDerivAt (intervalDomainLift (u t))
        (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y := by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
    have hpos : 0 < u t (⟨y, hyIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simpa [intervalDomainLift, hyIcc] using hpos
  have hpow0 :=
    hu_has.rpow_const (p := pExp - 1) (Or.inl (ne_of_gt hu_pos))
  have hpow :
      HasDerivAt (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
        (deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have htest_eq :
      intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
        =ᶠ[𝓝 y]
      fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simp only [intervalDomainLift, intervalDomainLpDiffusionTest, dif_pos hzIcc,
      abs_of_pos hpos]
    calc
      u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) =
        u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^
            ((pExp - 2) + 1) := by
          rw [Real.rpow_add hpos]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 1) := by
          congr 1
          ring
  have htest_has := hpow.congr_of_eventuallyEq htest_eq
  have hderiv_test :
      deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
        deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) :=
    htest_has.deriv
  rw [hderiv_test]
  ring
end
end Chemotaxis.Paper2
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity

theorem solution
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : 1 < pExp)
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t ≤
      (|params.χ₀| * (pExp - 1)) *
        intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) := by
  classical
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  set lu : ℝ → ℝ := intervalDomainLift (u t) with hlu
  set lv : ℝ → ℝ := intervalDomainLift (v t) with hlv
  set ltest : ℝ → ℝ :=
    intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) with hltest
  set F : ℝ → ℝ := intervalFlux params (u t) (v t) with hFdef
  have hCu : ContDiffOn ℝ 2 lu (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hCv : ContDiffOn ℝ 2 lv (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).2.1
  have htestC2 : ContDiffOn ℝ 2 ltest (Set.Icc (0 : ℝ) 1) := by
    rw [hltest]
    exact intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
      hsol ht0 htT
  have htestI : ContDiffOn ℝ 2 ltest (Set.Ioo (0 : ℝ) 1) :=
    htestC2.mono Set.Ioo_subset_Icc_self
  have htest_cont : ContinuousOn ltest (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact htestC2.continuousOn
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (flux_contDiffOn_Icc hsol ht).continuousOn
  have htest_deriv_has :
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ltest (deriv ltest x) x := by
    intro x hx
    exact ((htestI.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hFderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (deriv F x) x := by
    intro x hx
    exact (((flux_contDiffOn_Ioo_of_solution hsol ht).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have htest1_int : IntervalIntegrable (deriv ltest) volume 0 1 :=
    intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hdF_int : IntervalIntegrable (deriv F) volume 0 1 :=
    solution_deriv_flux_intervalIntegrable hsol ht
  obtain ⟨hbc0, hbc1⟩ := flux_endpoint_zero hsol ht
  have hIBP : (∫ y in (0 : ℝ)..1, ltest y * deriv F y)
      = - ∫ y in (0 : ℝ)..1, deriv ltest y * F y :=
    intervalFluxByParts_open htest_cont hF_cont htest_deriv_has hFderiv
      htest1_int hdF_int hbc0 hbc1
  have hchem_eq : intervalDomainLpChemotaxisIntegral params pExp u v t
      = ∫ y in (0 : ℝ)..1, ltest y * deriv F y := by
    rw [intervalDomainLpChemotaxisIntegral]
    change intervalDomainIntegral
      (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomain.chemotaxisDiv params (u t) (v t) x) = _
    rw [intervalDomainIntegral]
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    rw [intervalDomainLift_mul]
    have hchem : intervalDomainLift
        (intervalDomain.chemotaxisDiv params (u t) (v t)) y = deriv F y := by
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hFdef]
      rfl
    rw [hchem]
  set rhsCross : ℝ → ℝ := fun y =>
    lu y ^ (pExp - 1) * |deriv lu y| * |deriv lv y| /
      (1 + lv y) ^ params.β with hrhsCross
  set rhsCont : ℝ → ℝ := fun y =>
    lu y ^ (pExp - 1) *
      |derivWithin lu (Set.Icc (0 : ℝ) 1) y| *
        |derivWithin lv (Set.Icc (0 : ℝ) 1) y| /
      (1 + lv y) ^ params.β with hrhsCont
  have hlu_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < lu x := by
    intro x hx
    have hpos : 0 < u t (⟨x, hx⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simpa [hlu, intervalDomainLift, hx] using hpos
  have hvnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lv x :=
    solution_lift_v_nonneg_Icc hsol ht
  have hbase_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + lv x := by
    intro x hx
    have := hvnn x hx
    linarith
  have hrhsCont_cont : ContinuousOn rhsCont (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hlu_pow_c : ContinuousOn (fun y => lu y ^ (pExp - 1))
        (Set.Icc (0 : ℝ) 1) :=
      hCu.continuousOn.rpow_const
        (fun y hy => Or.inl (ne_of_gt (hlu_pos y hy)))
    have hdwu_c :
        ContinuousOn (fun y => |derivWithin lu (Set.Icc (0 : ℝ) 1) y|)
          (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_derivWithin_of_contDiffOn_two hCu).abs
    have hdwv_c :
        ContinuousOn (fun y => |derivWithin lv (Set.Icc (0 : ℝ) 1) y|)
          (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_derivWithin_of_contDiffOn_two hCv).abs
    have hnum_c : ContinuousOn
        (fun y =>
          lu y ^ (pExp - 1) *
            |derivWithin lu (Set.Icc (0 : ℝ) 1) y| *
              |derivWithin lv (Set.Icc (0 : ℝ) 1) y|)
        (Set.Icc (0 : ℝ) 1) :=
      (hlu_pow_c.mul hdwu_c).mul hdwv_c
    have hden_c : ContinuousOn
        (fun y => (1 + lv y) ^ params.β) (Set.Icc (0 : ℝ) 1) := by
      apply ContinuousOn.rpow_const (contDiffOn_const.add hCv).continuousOn
      intro x hx
      exact Or.inl (ne_of_gt (hbase_pos x hx))
    have hden_ne :
        ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 + lv x) ^ params.β ≠ 0 :=
      fun x hx => ne_of_gt (Real.rpow_pos_of_pos (hbase_pos x hx) _)
    exact hnum_c.div hden_c hden_ne
  have hrhsCross_int : IntervalIntegrable rhsCross volume 0 1 := by
    have hcontII : IntervalIntegrable rhsCont volume 0 1 :=
      hrhsCont_cont.intervalIntegrable
    refine hcontII.congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by
      simp
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    simp only [Set.mem_singleton_iff]
    by_contra hy1
    have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
    apply hne
    have hdu_eq : derivWithin lu (Set.Icc (0 : ℝ) 1) y = deriv lu y :=
      (deriv_eq_derivWithin_interior hyIoo).symm
    have hdv_eq : derivWithin lv (Set.Icc (0 : ℝ) 1) y = deriv lv y :=
      (deriv_eq_derivWithin_interior hyIoo).symm
    simp only [hrhsCont, hrhsCross, hdu_eq, hdv_eq]
  have hlhs_int : IntervalIntegrable
      (fun y => params.χ₀ * (deriv ltest y * F y)) volume 0 1 :=
    (htest1_int.mul_continuousOn hF_cont).const_mul params.χ₀
  have hrhs_int : IntervalIntegrable
      (fun y => (|params.χ₀| * (pExp - 1)) * rhsCross y) volume 0 1 :=
    hrhsCross_int.const_mul _
  have hptw : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      params.χ₀ * (deriv ltest y * F y) ≤
        (|params.χ₀| * (pExp - 1)) * rhsCross y := by
    intro y hy
    have hluy_pos : 0 < lu y := hlu_pos y hy
    have hDpos : 0 < (1 + lv y) ^ params.β :=
      Real.rpow_pos_of_pos (hbase_pos y hy) _
    have hp_nonneg : 0 ≤ pExp - 1 := by
      linarith
    have hpow_nonneg : 0 ≤ lu y ^ (pExp - 2) :=
      Real.rpow_nonneg hluy_pos.le _
    set c : ℝ :=
      ((pExp - 1) * lu y ^ (pExp - 2) * lu y) /
        (1 + lv y) ^ params.β with hcdef
    have hc : 0 ≤ c := by
      rw [hcdef]
      exact div_nonneg
        (mul_nonneg (mul_nonneg hp_nonneg hpow_nonneg) hluy_pos.le)
        hDpos.le
    have hpow_lu : lu y ^ (pExp - 2) * lu y = lu y ^ (pExp - 1) := by
      calc
        lu y ^ (pExp - 2) * lu y =
            lu y ^ (pExp - 2) * lu y ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = lu y ^ ((pExp - 2) + 1) := by
            rw [Real.rpow_add hluy_pos]
        _ = lu y ^ (pExp - 1) := by
            congr 1
            ring
    have hcoef_eq :
        (pExp - 1) * lu y ^ (pExp - 2) * lu y =
          (pExp - 1) * lu y ^ (pExp - 1) := by
      calc
        (pExp - 1) * lu y ^ (pExp - 2) * lu y =
            (pExp - 1) * (lu y ^ (pExp - 2) * lu y) := by
            ring
        _ = (pExp - 1) * lu y ^ (pExp - 1) := by
            rw [hpow_lu]
    have htest_deriv :
        deriv ltest y =
          (pExp - 1) * lu y ^ (pExp - 2) * deriv lu y := by
      rw [hltest, hlu]
      exact intervalDomain_lp_diffusion_test_deriv_eq
        (pExp := pExp) hsol ht0 htT hy
    have habs : params.χ₀ * deriv lu y * deriv lv y
        ≤ |params.χ₀| * |deriv lu y| * |deriv lv y| := by
      have h := le_abs_self (params.χ₀ * deriv lu y * deriv lv y)
      rwa [abs_mul, abs_mul] at h
    have hL : params.χ₀ * (deriv ltest y * F y)
        = c * (params.χ₀ * deriv lu y * deriv lv y) := by
      rw [htest_deriv, hFdef]
      simp only [intervalFlux]
      rw [hcdef]
      ring
    have hR : (|params.χ₀| * (pExp - 1)) * rhsCross y
        = c * (|params.χ₀| * |deriv lu y| * |deriv lv y|) := by
      rw [hcdef]
      simp only [hrhsCross]
      rw [hcoef_eq]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left habs hc
  calc
    -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t
        = ∫ y in (0 : ℝ)..1,
            params.χ₀ * (deriv ltest y * F y) := by
          rw [hchem_eq, hIBP, intervalIntegral.integral_const_mul]
          ring
    _ ≤ ∫ y in (0 : ℝ)..1,
          (|params.χ₀| * (pExp - 1)) * rhsCross y :=
        intervalIntegral.integral_mono_on (by norm_num) hlhs_int hrhs_int hptw
    _ =
        (|params.χ₀| * (pExp - 1)) *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
