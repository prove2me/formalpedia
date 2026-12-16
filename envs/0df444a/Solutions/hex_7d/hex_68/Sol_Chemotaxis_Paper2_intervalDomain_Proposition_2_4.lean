-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_Proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:46.576557+00:00
-- url     : https://prove2.me/submissions/e6d44ac2-c267-4c75-9be1-ac6f01b89f35

import Definitions.hex_d4.hex_37.Def_Chemotaxis_Paper2_IntervalDomainL2PDEIntegral
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
import Definitions.hex_6a.hex_e0.Def_Chemotaxis_Paper2_IntervalDomainMass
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
import Mathlib.Analysis.Convex.Integral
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
import Theorems.hex_4f.hex_b7.Thm_Chemotaxis_Paper2_intervalDomain_Paper2MassComparisonPrinciple

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- Proposition 2.4 from the two named missing analytic facts: the no-flux
mass derivative identity and the resulting ODE comparison principle. -/
theorem Proposition_2_4.of_mass_derivative_identity_and_comparison
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params}
    (hmassDeriv : Paper2MassDerivativeIdentity D p)
    (hcompare : Paper2MassComparisonPrinciple D p) :
    Proposition_2_4 D p := by
  intro u₀ hu₀ T hT u v hsol htrace
  exact hcompare u₀ hu₀ T hT u v hsol htrace
    (hmassDeriv T hT u v hsol)
end
end Chemotaxis.Paper2
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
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
/-- **Continuity of `deriv (lift (u τ))` on the CLOSED `[0,1]`** for a classical
solution.  Interior continuity is from `C²` (conjunct from `.2.2.1`); endpoint
continuity (within `[0,1]`) is the genuine one-sided Neumann limit
`deriv(lift u) → 0` (conjunct 6) glued with the recorded endpoint value
`deriv(lift u) e = 0` (conjunct 7) — both sides agree with the value `0`. -/
theorem solution_deriv_lift_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Icc (0:ℝ) 1) := by
  classical
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have h6 := (hsol.regularity.2.2.2.1 τ hτ).1
  obtain ⟨htend0, htend1⟩ := h6
  have hbc0 : deriv (intervalDomainLift (u τ)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.1
  have hbc1 : deriv (intervalDomainLift (u τ)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.2
  -- interior continuity of `deriv` (C² ⇒ `deriv` continuous on the open interior).
  have hint : ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  -- now glue continuity at the endpoints.
  intro e he
  rcases eq_or_lt_of_le he.1 with he0 | he0
  · -- e = 0.
    subst he0
    rw [ContinuousWithinAt]
    rw [hbc0, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ) < 1)]
    -- `𝓝[≥] 0 = 𝓝[>] 0 ⊔ pure 0`; tendsto along each.
    have hsplit : 𝓝[Set.Ici (0:ℝ)] 0 = 𝓝[Set.Ioi (0:ℝ)] 0 ⊔ 𝓝[{(0:ℝ)}] 0 := by
      rw [← nhdsWithin_union, Set.Ioi_union_left]
    rw [hsplit, Filter.tendsto_sup]
    refine ⟨htend0, ?_⟩
    rw [nhdsWithin_singleton]
    have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (0:ℝ)
    rwa [hbc0] at this
  · rcases eq_or_lt_of_le he.2 with he1 | he1
    · -- e = 1.
      subst he1
      rw [ContinuousWithinAt]
      rw [hbc1, nhdsWithin_Icc_eq_nhdsLE (by norm_num : (0:ℝ) < 1)]
      have hsplit : 𝓝[Set.Iic (1:ℝ)] 1 = 𝓝[Set.Iio (1:ℝ)] 1 ⊔ 𝓝[{(1:ℝ)}] 1 := by
        rw [← nhdsWithin_union, Set.Iio_union_right]
      rw [hsplit, Filter.tendsto_sup]
      refine ⟨htend1, ?_⟩
      rw [nhdsWithin_singleton]
      have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (1:ℝ)
      rwa [hbc1] at this
    · -- interior.
      have hcw : ContinuousWithinAt (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) e :=
        hint e ⟨he0, he1⟩
      exact hcw.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Ioo ⟨he0, he1⟩))
/-- Interior `HasDerivAt` of the lift of a `u`-difference (and of its derivative
field) for a classical solution, with the second derivative the abstract Laplacian.
The genuine input is the `C²` interior regularity (`.2.2.1`). -/
theorem lift_hasDerivAt_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (u τ)) (deriv (intervalDomainLift (u τ)) x) x
      ∧ HasDerivAt (deriv (intervalDomainLift (u τ)))
          (deriv (fun z => deriv (intervalDomainLift (u τ)) z) x) x := by
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have hd1 : DifferentiableAt ℝ (intervalDomainLift (u τ)) x :=
    (hC1.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  have hC1d : ContDiffOn ℝ 1 (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv (intervalDomainLift (u τ))) x :=
    (hC1d.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩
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
open Chemotaxis.IntervalEllipticCharacterization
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
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
theorem intervalDomainMassIntegrand_hasDerivAt_interior
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => intervalDomainLift (u r) y)
      (intervalDomainMassTimeDerivIntegrand u s y) s := by
  classical
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hxIoo : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hw : HasDerivAt (fun r : ℝ => u r x) (intervalDomain.timeDeriv u s x) s :=
    intervalDomain_timeDeriv_isGenuine hsol hxIoo hs
  have hfun : (fun r : ℝ => intervalDomainLift (u r) y) = fun r : ℝ => u r x :=
    funext hlift
  have hval :
      intervalDomainMassTimeDerivIntegrand u s y = intervalDomain.timeDeriv u s x := by
    unfold intervalDomainMassTimeDerivIntegrand
    rw [hfun]
    rfl
  rw [hfun, hval]
  exact hw
theorem intervalDomainMass_hasDerivAt_of_slabContinuous
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T)
    (hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun y => intervalDomainLift (u s) y)
          intervalDomainInteriorMeasure)
    (hF_int : IntervalIntegrable (fun y => intervalDomainLift (u t) y) volume 0 1)
    (hF'_meas : AEStronglyMeasurable
        (intervalDomainMassTimeDerivIntegrand u t) intervalDomainInteriorMeasure)
    (hslab : ContinuousOn
        (Function.uncurry (intervalDomainMassTimeDerivIntegrand u))
        (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun s => intervalDomain.integral (u s))
      (∫ y in (0 : ℝ)..1, intervalDomainMassTimeDerivIntegrand u t y) t := by
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => intervalDomainLift (u r) y)
          (intervalDomainMassTimeDerivIntegrand u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall
      (fun y hy s hs => intervalDomainMassIntegrand_hasDerivAt_interior hsol hy (hball hs))
  have hderiv :
      HasDerivAt
        (fun s => ∫ y in (0 : ℝ)..1, intervalDomainLift (u s) y)
        (∫ y in (0 : ℝ)..1, intervalDomainMassTimeDerivIntegrand u t y) t :=
    intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff
  change HasDerivAt
    (fun s => intervalDomainIntegral (u s))
    (∫ y in (0 : ℝ)..1, intervalDomainMassTimeDerivIntegrand u t y) t
  unfold intervalDomainIntegral
  exact hderiv
theorem intervalDomainMassTimeDerivIntegrand_integral_eq_timeDeriv
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    (∫ y in (0 : ℝ)..1, intervalDomainMassTimeDerivIntegrand u t y)
      = intervalDomain.integral (fun x => intervalDomain.timeDeriv u t x) := by
  classical
  change _ = intervalDomainIntegral (fun x => intervalDomain.timeDeriv u t x)
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
    intro r
    simp [intervalDomainLift, hy]
  have hfun : (fun r : ℝ => intervalDomainLift (u r) y) =
      fun r : ℝ => u r ⟨y, hy⟩ := funext hlift
  unfold intervalDomainMassTimeDerivIntegrand
  rw [hfun]
  simp [intervalDomain, intervalDomainLift, hy]
theorem intervalDomain_mass_hasDerivAt
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (intervalDomain.integral (fun x => intervalDomain.timeDeriv u t x)) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint : ContinuousOn
      (Function.uncurry (intervalDomainMassTimeDerivIntegrand u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.1.1
  have hslab : ContinuousOn
      (Function.uncurry (intervalDomainMassTimeDerivIntegrand u))
      (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hderiv_slice : ContinuousOn (intervalDomainMassTimeDerivIntegrand u t)
      (Set.Icc (0 : ℝ) 1) :=
    intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainMassTimeDerivIntegrand u t) intervalDomainInteriorMeasure :=
    (hderiv_slice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hfield : ContinuousOn
      (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.2.1
  have hslice : ContinuousOn (fun x => intervalDomainLift (u t) x)
      (Set.Icc (0 : ℝ) 1) :=
    intervalDomain_continuousOn_timeSlice hfield ht
  have hF_int : IntervalIntegrable (fun y => intervalDomainLift (u t) y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (zero_le_one)]
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => intervalDomainLift (u s) y)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((intervalDomain_continuousOn_timeSlice hfield hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hHD := intervalDomainMass_hasDerivAt_of_slabContinuous hsol hδ hball
    hF_meas hF_int hF'_meas hslab
  convert hHD using 1
  exact (intervalDomainMassTimeDerivIntegrand_integral_eq_timeDeriv u t).symm
theorem intervalDomain_laplacian_integral_eq_zero
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomain.integral (fun x => intervalDomain.laplacian (u t) x) = 0 := by
  classical
  set w : ℝ → ℝ := intervalDomainLift (u t) with hw
  set w' : ℝ → ℝ := deriv w with hw'
  set w'' : ℝ → ℝ := fun y => deriv (fun z : ℝ => deriv w z) y with hw''
  have hCu : ContDiffOn ℝ 2 w (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hCuI : ContDiffOn ℝ 2 w (Set.Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).1
  have hw_cont : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
    continuous_const.continuousOn
  have hw'_cont : ContinuousOn w' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (zero_le_one)]
    rw [hw']
    exact solution_deriv_lift_continuousOn_Icc hsol ht
  have hconst_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := by
    intro x hx
    exact hasDerivAt_const x (1 : ℝ)
  have hwderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w' (w'' x) x := by
    intro x hx
    rw [hw', hw'']
    exact (lift_hasDerivAt_interior hsol ht hx).2
  have hzero_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hw''int : IntervalIntegrable w'' volume 0 1 := by
    rw [hw'']
    have hlap_int :
        IntervalIntegrable
          (intervalDomainLift (fun x => intervalDomain.laplacian (u t) x)) volume 0 1 :=
      intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn hCu
    refine IntervalIntegrable.congr ?_ hlap_int
    intro y hy
    rw [Set.uIoc_of_le (zero_le_one)] at hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    simp [intervalDomain, intervalDomainLaplacian, intervalDomainLift, hyIcc, hw]
  have hbc0 : w' 0 = 0 := by
    rw [hw', hw]
    exact (hsol.regularity.2.2.2.2.1 t ht).1.2.1
  have hbc1 : w' 1 = 0 := by
    rw [hw', hw]
    exact (hsol.regularity.2.2.2.2.1 t ht).1.2.2
  have hmain :
      (∫ y in (0 : ℝ)..1, (1 : ℝ) * w'' y) =
        - ∫ y in (0 : ℝ)..1, (0 : ℝ) * w' y :=
    intervalFluxByParts_open hw_cont hw'_cont hconst_deriv hwderiv
      hzero_int hw''int hbc0 hbc1
  have hlap :
      intervalDomain.integral (fun x => intervalDomain.laplacian (u t) x)
        = ∫ y in (0 : ℝ)..1, w'' y := by
    change intervalDomainIntegral (fun x => intervalDomain.laplacian (u t) x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (zero_le_one)] at hy
    simp [intervalDomain, intervalDomainLaplacian, intervalDomainLift, hy, hw, hw'']
  rw [hlap]
  simpa using hmain
theorem intervalDomain_chemotaxisDiv_integral_eq_zero
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomain.integral (fun x => intervalDomain.chemotaxisDiv p (u t) (v t) x) = 0 := by
  classical
  set F : ℝ → ℝ := intervalFlux p (u t) (v t) with hF
  have hconst_cont : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
    continuous_const.continuousOn
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (zero_le_one)]
    exact (flux_contDiffOn_Icc hsol ht).continuousOn
  have hconst_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := by
    intro x hx
    exact hasDerivAt_const x (1 : ℝ)
  have hFderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (deriv F x) x := by
    intro x hx
    rw [hF]
    exact (((flux_contDiffOn_Ioo_of_solution hsol ht).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hzero_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hF'int : IntervalIntegrable (deriv F) volume 0 1 := by
    rw [hF]
    exact solution_deriv_flux_intervalIntegrable hsol ht
  obtain ⟨hbc0, hbc1⟩ := flux_endpoint_zero hsol ht
  have hmain :
      (∫ y in (0 : ℝ)..1, (1 : ℝ) * deriv F y) =
        - ∫ y in (0 : ℝ)..1, (0 : ℝ) * F y :=
    intervalFluxByParts_open hconst_cont hF_cont hconst_deriv hFderiv
      hzero_int hF'int (by rwa [hF]) (by rwa [hF])
  have hchem :
      intervalDomain.integral (fun x => intervalDomain.chemotaxisDiv p (u t) (v t) x)
        = ∫ y in (0 : ℝ)..1, deriv F y := by
    change intervalDomainIntegral
      (fun x => intervalDomain.chemotaxisDiv p (u t) (v t) x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (zero_le_one)] at hy
    have hbranch :
        intervalDomainLift
          (fun x => intervalDomain.chemotaxisDiv p (u t) (v t) x) y
          = intervalDomain.chemotaxisDiv p (u t) (v t) ⟨y, hy⟩ := by
      simp [intervalDomainLift, hy]
    rw [hbranch]
    rw [hF]
    rfl
  rw [hchem]
  simpa using hmain
theorem intervalDomainLift_reaction_intervalIntegrable_of_regularity
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift
        (fun x => u t x * (p.a - p.b * (u t x) ^ p.α))) volume 0 1 := by
  classical
  have hreg7 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hcont_u : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    hreg7.continuousOn
  have hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    have : intervalDomainLift (u t) y = u t ⟨y, hy⟩ := by
      simp [intervalDomainLift, hy]
    rw [this]
    exact ne_of_gt (hsol.u_pos_prime ht0 htT)
  have hpow : ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ p.α)
      (Set.Icc (0 : ℝ) 1) :=
    hcont_u.rpow_const (fun y hy => Or.inl (hpos y hy))
  have hcomp : ContinuousOn
      (fun y => intervalDomainLift (u t) y *
        (p.a - p.b * (intervalDomainLift (u t) y) ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    hcont_u.mul (continuousOn_const.sub (continuousOn_const.mul hpow))
  have hEq : Set.EqOn
      (intervalDomainLift
        (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)))
      (fun y => intervalDomainLift (u t) y *
        (p.a - p.b * (intervalDomainLift (u t) y) ^ p.α))
      (Set.Icc (0 : ℝ) 1) := by
    intro y hy
    simp [intervalDomainLift, hy]
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (zero_le_one)]
  exact hcomp.congr hEq
theorem intervalDomain_timeDeriv_integral_eq_reaction
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (fun x => intervalDomain.timeDeriv u t x) =
      intervalDomain.integral
        (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) := by
  classical
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  let A : ℝ → ℝ :=
    intervalDomainLift (fun x => intervalDomain.laplacian (u t) x)
  let B : ℝ → ℝ :=
    intervalDomainLift (fun x => intervalDomain.chemotaxisDiv p (u t) (v t) x)
  let C : ℝ → ℝ :=
    intervalDomainLift (fun x => u t x * (p.a - p.b * (u t x) ^ p.α))
  have hAint : IntervalIntegrable A volume 0 1 := by
    dsimp [A]
    exact intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn
      ((hsol.regularity.2.2.2.2.1 t ht).1.1)
  have hBint : IntervalIntegrable B volume 0 1 := by
    dsimp [B]
    exact intervalDomainLift_chemDiv_intervalIntegrable_of_regularity hsol ht0 htT
  have hCint : IntervalIntegrable C volume 0 1 := by
    dsimp [C]
    exact intervalDomainLift_reaction_intervalIntegrable_of_regularity hsol ht0 htT
  have htime :
      intervalDomain.integral (fun x => intervalDomain.timeDeriv u t x) =
        ∫ y in (0 : ℝ)..1, (A y - p.χ₀ * B y + C y) := by
    change intervalDomainIntegral (fun x => intervalDomain.timeDeriv u t x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
      have heq : {y : ℝ | ¬ y ≠ 1} = ({1} : Set ℝ) := by
        ext y
        simp
      rw [MeasureTheory.ae_iff, heq]
      exact Real.volume_singleton
    filter_upwards [hne1] with y hyne hymem
    rw [Set.uIoc_of_le (zero_le_one)] at hymem
    have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
    have hxin : (⟨y, hyIcc⟩ : intervalDomain.Point) ∈ intervalDomain.inside := hyIoo
    have hpde := hsol.pde_u ht0 htT hxin
    simpa only [A, B, C, intervalDomainLift, dif_pos hyIcc] using hpde
  have hsplit :
      (∫ y in (0 : ℝ)..1, (A y - p.χ₀ * B y + C y)) =
        (∫ y in (0 : ℝ)..1, A y) -
          p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
            ∫ y in (0 : ℝ)..1, C y := by
    have hAB : IntervalIntegrable (fun y => A y - p.χ₀ * B y) volume 0 1 :=
      hAint.sub (hBint.const_mul p.χ₀)
    rw [intervalIntegral.integral_add hAB hCint,
      intervalIntegral.integral_sub hAint (hBint.const_mul p.χ₀),
      intervalIntegral.integral_const_mul]
  have hAzero : (∫ y in (0 : ℝ)..1, A y) = 0 := by
    dsimp [A]
    have hsimpa := intervalDomain_laplacian_integral_eq_zero hsol ht
    exact hsimpa
  have hBzero : (∫ y in (0 : ℝ)..1, B y) = 0 := by
    dsimp [B]
    have hsimpa := intervalDomain_chemotaxisDiv_integral_eq_zero hsol ht
    exact hsimpa
  have hCeq :
      (∫ y in (0 : ℝ)..1, C y) =
        intervalDomain.integral
          (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) := by
    rfl
  rw [htime, hsplit, hAzero, hBzero, hCeq]
  ring
theorem intervalDomain_Paper2MassDerivativeIdentity
    (p : CM2Params) :
    Paper2MassDerivativeIdentity intervalDomain p := by
  intro T hT u v hsol t ht0 htT
  have hderiv :=
    intervalDomain_mass_hasDerivAt hsol (t := t)
      (show t ∈ Set.Ioo (0 : ℝ) T from ⟨ht0, htT⟩)
  have hEq :=
    intervalDomain_timeDeriv_integral_eq_reaction hsol ht0 htT
  rwa [← hEq]
end
end Chemotaxis.Paper2
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
open Chemotaxis

theorem solution
    (p : CM2Params) :
    Proposition_2_4 intervalDomain p :=
  Proposition_2_4.of_mass_derivative_identity_and_comparison
    (intervalDomain_Paper2MassDerivativeIdentity p)
    (intervalDomain_Paper2MassComparisonPrinciple p)
