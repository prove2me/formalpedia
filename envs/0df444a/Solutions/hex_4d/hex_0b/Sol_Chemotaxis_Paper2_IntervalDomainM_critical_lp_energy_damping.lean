-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.critical_lp_energy_damping
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:48.378355+00:00
-- url     : https://prove2.me/submissions/4f5c5c01-982c-428d-a992-dd05d2c3a0f5

import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension
import Theorems.hex_ad.hex_1d.Thm_Chemotaxis_IntervalDomainExistence_IntervalAgmonInterpolation_unitIntervalPositiveAgmonInterpolation
import Theorems.hex_f2.hex_c5.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_elliptic_gradient_control

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- Helper: under continuous `M` on `(0, T)` and the pointwise-nonpositive-derivative
hypothesis above a threshold, the threshold persists backwards through `(0, t₀]`
whenever it is exceeded at `t₀`.  Proved by a `sSup` closed-set argument plus
Mathlib's `antitoneOn_of_deriv_nonpos`. -/
lemma threshold_persists_below_of_hasDerivAt_nonpos
    {M : ℝ → ℝ} {t₀ threshold T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_T : t₀ < T)
    (hM_cont : ContinuousOn M (Set.Ioo 0 T))
    (hM_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, threshold < M t →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d t)
    (hM_t₀ : threshold < M t₀) :
    ∀ t ∈ Set.Ioc (0 : ℝ) t₀, threshold < M t := by
  have _ := ht₀_pos
  intro t ht
  obtain ⟨ht_pos, ht_le⟩ := ht
  by_contra h_le
  push Not at h_le
  -- h_le : M t ≤ threshold; M t₀ > threshold ⇒ t ≠ t₀
  have ht_lt_t₀ : t < t₀ := by
    rcases lt_or_eq_of_le ht_le with h | h
    · exact h
    · exfalso
      rw [h] at h_le
      linarith
  -- Closed bounded nonempty set S of times in [t, t₀] where M ≤ threshold
  set S : Set ℝ := Set.Icc t t₀ ∩ M ⁻¹' Set.Iic threshold with hS_def
  have ht_in_S : t ∈ S := ⟨⟨le_refl t, ht_le⟩, h_le⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun s hs => hs.1.2⟩
  have hS_ne : S.Nonempty := ⟨t, ht_in_S⟩
  -- M continuous on Icc t t₀ via restriction
  have hIcc_sub_Ioo : Set.Icc t t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos h1, lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc : ContinuousOn M (Set.Icc t t₀) := hM_cont.mono hIcc_sub_Ioo
  -- S is closed
  have hS_closed : IsClosed S :=
    hM_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- Sup of S is in S (closed bounded nonempty in ℝ)
  set s_star := sSup S with hs_star_def
  have hs_star_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  obtain ⟨⟨hs_star_t_le, hs_star_le_t₀⟩, hs_star_M_raw⟩ := hs_star_mem
  have hs_star_M : M s_star ≤ threshold := hs_star_M_raw
  -- s_star < t₀ since M s_star ≤ threshold < M t₀
  have hs_star_lt_t₀ : s_star < t₀ := by
    rcases lt_or_eq_of_le hs_star_le_t₀ with h | h
    · exact h
    · exfalso
      rw [h] at hs_star_M
      linarith
  -- For s ∈ Ioc s_star t₀, M s > threshold (else s ∈ S, contradicting sup)
  have hM_gt_on_Ioc :
      ∀ s ∈ Set.Ioc s_star t₀, threshold < M s := by
    intro s ⟨hs_gt, hs_le⟩
    by_contra hM_le
    push Not at hM_le
    have hs_in_S : s ∈ S := ⟨⟨le_trans hs_star_t_le hs_gt.le, hs_le⟩, hM_le⟩
    have := le_csSup hS_bdd hs_in_S
    linarith
  -- Apply antitoneOn_of_deriv_nonpos on Icc s_star t₀
  have hConvex : Convex ℝ (Set.Icc s_star t₀) := convex_Icc _ _
  have hIcc_sub_Ioo' : Set.Icc s_star t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le h1),
      lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc' : ContinuousOn M (Set.Icc s_star t₀) :=
    hM_cont.mono hIcc_sub_Ioo'
  -- For each t' ∈ interior Icc s_star t₀ = Ioo s_star t₀: M > threshold, hence
  -- DifferentiableAt M t' with deriv ≤ 0.
  have hM_deriv_Ioo :
      ∀ t' ∈ Set.Ioo s_star t₀,
        DifferentiableAt ℝ M t' ∧ deriv M t' ≤ 0 := by
    intro t' ht'
    have ht'_in_Ioc : t' ∈ Set.Ioc s_star t₀ := ⟨ht'.1, ht'.2.le⟩
    have ht'_gt : threshold < M t' := hM_gt_on_Ioc t' ht'_in_Ioc
    have ht'_in_Ioo : t' ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le ht'.1.le),
        lt_of_lt_of_le ht'.2 ht₀_T.le⟩
    obtain ⟨d, hd_nonpos, hd⟩ := hM_deriv t' ht'_in_Ioo ht'_gt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hd_nonpos
  have hDiff_Ioo : DifferentiableOn ℝ M (Set.Ioo s_star t₀) := fun t' ht' =>
    (hM_deriv_Ioo t' ht').1.differentiableWithinAt
  have hDeriv_nonpos : ∀ t' ∈ interior (Set.Icc s_star t₀), deriv M t' ≤ 0 := by
    intro t' ht'
    rw [interior_Icc] at ht'
    exact (hM_deriv_Ioo t' ht').2
  have hAntitone : AntitoneOn M (Set.Icc s_star t₀) := by
    apply antitoneOn_of_deriv_nonpos hConvex hM_cont_Icc'
    · rw [interior_Icc]
      exact hDiff_Ioo
    · exact hDeriv_nonpos
  -- Apply antitone at s_star and t₀
  have : M t₀ ≤ M s_star := hAntitone
    (Set.left_mem_Icc.mpr hs_star_le_t₀)
    (Set.right_mem_Icc.mpr hs_star_le_t₀)
    hs_star_le_t₀
  linarith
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
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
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
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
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
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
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
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomainPowerDeriv_integral_eq_timeTerm
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) =
      intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) := by
  change _ = intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
    intro r; simp [intervalDomainLift, hy]
  unfold intervalDomainPowerDeriv
  rw [hlift t, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r ⟨y, hy⟩) from funext hlift]
  simp [intervalDomain, intervalDomainLift, hy]
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
theorem intervalDomainPowerTimeTerm_eq_scaled_weighted
    (q t : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) =
      q * intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  change intervalDomainIntegral _ = q * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hL : intervalDomainLift
      (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y =
      q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := by
    simp [intervalDomainLift, hy, x]
  have hR : intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y =
      intervalDomainLpEnergyWeightedTimeTerm q u t x := by
    simp [intervalDomainLift, hy, x]
  have hpow : (u t x) ^ (q - 2) * u t x = (u t x) ^ (q - 1) := by
    calc
      (u t x) ^ (q - 2) * u t x
          = (u t x) ^ (q - 2) * (u t x) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (u t x) ^ ((q - 2) + 1) := by
            rw [← Real.rpow_add (hpos x)]
      _ = (u t x) ^ (q - 1) := by ring_nf
  calc
    intervalDomainLift
        (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y
        = q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := hL
    _ = q * intervalDomainLpEnergyWeightedTimeTerm q u t x := by
        unfold intervalDomainLpEnergyWeightedTimeTerm
        rw [abs_of_pos (hpos x), ← hpow]
        ring
    _ = q * intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y := by
        rw [hR]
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {x : intervalDomain.Point} (_hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
theorem power_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hslice := timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (u_pos hsol hs.1 hs.2 x)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r
    rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
theorem powerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x := u_pos hsol ht.1 ht.2 x
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
theorem powerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := powerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((power_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      power_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
/-- The Lp time chain rule for a faithful `u ^ m` classical solution. -/
theorem lp_energy_hLpTime
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomainLpEnergy q u τ) t =
      q * intervalDomain.integral
        (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  have hplain0 := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have hplain : HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x)) t :=
    hplain0.congr_deriv (intervalDomainPowerDeriv_integral_eq_timeTerm q u t)
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[𝓝 t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (q := q) (u := u) (t := s)
      (fun x => u_pos hsol hs.1 hs.2 x)
  have habs := heq.hasDerivAt_iff.mpr hplain
  rw [habs.deriv]
  exact intervalDomainPowerTimeTerm_eq_scaled_weighted q t u
    (fun x => u_pos hsol ht0 htT x)
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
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
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
theorem intervalDomain_integral_abs_sub_le_supNorm
    (f g : intervalDomain.Point → ℝ)
    (hf : IntervalIntegrable (intervalDomainLift f) volume 0 1)
    (hg : IntervalIntegrable (intervalDomainLift g) volume 0 1)
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x - g x|))) :
    |intervalDomain.integral f - intervalDomain.integral g| ≤
      intervalDomain.supNorm (fun x => f x - g x) := by
  classical
  change |intervalDomainIntegral f - intervalDomainIntegral g| ≤
    intervalDomainSupNorm (fun x => f x - g x)
  have hsub :
      intervalDomainIntegral f - intervalDomainIntegral g =
        ∫ y in (0 : ℝ)..1, (intervalDomainLift f y - intervalDomainLift g y) := by
    unfold intervalDomainIntegral
    rw [intervalIntegral.integral_sub hf hg]
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (C := intervalDomainSupNorm (fun x => f x - g x))
    (f := fun y => intervalDomainLift f y - intervalDomainLift g y) (by
      intro y hyu
      rw [Set.uIoc_of_le (zero_le_one)] at hyu
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hyu.1, hyu.2⟩
      have hle :
          |f ⟨y, hy⟩ - g ⟨y, hy⟩| ≤
            intervalDomainSupNorm (fun x => f x - g x) := by
        unfold intervalDomainSupNorm
        exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
      simpa [intervalDomainLift, hy, Real.norm_eq_abs] using hle)
  simpa using hnorm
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
    u_pos hsol ht0 htT ⟨y, hy⟩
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
  have hupos : 0 < u t ⟨y, hyIcc⟩ := u_pos hsol ht0 htT ⟨y, hyIcc⟩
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
      u_pos hsol ht0 htT ⟨z, hzIcc⟩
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
theorem logistic_exact
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpLogisticIntegral p pExp u t =
      p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) := by
  have hleft := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hpowp : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ pExp) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn.rpow_const
        (p := pExp)
        (fun y hy => Or.inl (ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)))
  have hpowhigh : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ (pExp + p.α)) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn.rpow_const
        (p := pExp + p.α)
        (fun y hy => Or.inl (ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)))
  have hpLift :
      (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ pExp) y) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ pExp := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp [intervalDomainLift, hy]
  have hhighLift :
      (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ (pExp + p.α)) y) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ (pExp + p.α) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp [intervalDomainLift, hy]
  unfold intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1, intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) y) =
    p.a * (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x => (u t x) ^ pExp) y) -
      p.b * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ (pExp + p.α)) y)
  rw [hpLift, hhighLift]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hpowp.const_mul p.a)
      (hpowhigh.const_mul p.b)]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp only [intervalDomainLift, hy, dif_pos, intervalDomainLpDiffusionTest,
    abs_of_pos (u_pos hsol ht0 htT ⟨y, hy⟩)]
  have halg (U : ℝ) (hUpos : 0 < U) :
      U ^ (pExp - 2) * U * (U * (p.a - p.b * U ^ p.α)) =
        p.a * U ^ pExp - p.b * U ^ (pExp + p.α) := by
    have hmul1 : U ^ (pExp - 2) * U = U ^ (pExp - 1) := by
      calc
        U ^ (pExp - 2) * U = U ^ (pExp - 2) * U ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = U ^ ((pExp - 2) + 1) := by rw [Real.rpow_add hUpos]
        _ = U ^ (pExp - 1) := by congr 1; ring
    have h1 : U ^ (pExp - 2) * U * U = U ^ pExp := by
      calc
        U ^ (pExp - 2) * U * U = U ^ (pExp - 1) * U := by rw [hmul1]
        _ = U ^ (pExp - 1) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ ((pExp - 1) + 1) := by rw [Real.rpow_add hUpos]
        _ = U ^ pExp := by congr 1; ring
    have h2 : U ^ pExp * U ^ p.α = U ^ (pExp + p.α) := by
      rw [← Real.rpow_add hUpos]
    rw [show U ^ (pExp - 2) * U * (U * (p.a - p.b * U ^ p.α)) =
        (U ^ (pExp - 2) * U * U) * (p.a - p.b * U ^ p.α) by ring,
      h1]
    calc
      U ^ pExp * (p.a - p.b * U ^ p.α) =
          p.a * U ^ pExp - p.b * (U ^ pExp * U ^ p.α) := by ring
      _ = p.a * U ^ pExp - p.b * U ^ (pExp + p.α) := by rw [h2]
  exact halg _ (u_pos hsol ht0 htT _)
/-- Exact weighted Lp identity for the published general-`m` equation. -/
theorem weightedLpEnergy_identity
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t +
        p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
        p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by
  have htime := lp_energy_hLpTime (q := pExp) hsol ht0 htT
  have hpde := pdeIntegral (pExp := pExp) hsol ht0 htT
  have hibp := diffusion_ibp (pExp := pExp) hsol ht0 htT
  have hdiff := diffusion_dissipation_eq (pExp := pExp) hsol ht0 htT
  have hchem := chemotaxis_ibp (pExp := pExp) hsol ht0 htT
  have hlog := logistic_exact (pExp := pExp) hsol ht0 htT
  have hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1
  have hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1
  have hboundary : intervalDomainNeumannBoundaryTerm
      (intervalDomainLpDiffusionTest pExp u t) (u t) = 0 :=
    intervalDomain_neumannBoundaryTerm_eq_zero _ _ hNeuR hNeuL
  have hscaled : (1 / pExp) *
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) := by
    rw [htime]
    field_simp [hpExp]
  rw [hscaled, hpde, hibp, hboundary, zero_sub, hdiff, hlog]
  calc
    -((pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t) -
          p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          (p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) -
            p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α))) +
          (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t +
          p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) =
        -p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by ring
    _ = p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
          p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by
      rw [hchem]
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
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
theorem powerEnergy_one_eq_mass
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainPowerEnergy 1 u t = intervalDomain.integral (u t) := by
  unfold intervalDomainPowerEnergy intervalDomain intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [Real.rpow_one]
/-- The mass is genuinely differentiable at every positive interior time. -/
theorem mass_hasDerivAt
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (deriv (fun τ => intervalDomain.integral (u τ)) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := (1 : ℝ)) hsol ⟨ht0, htT⟩
  have hfun : (fun τ => intervalDomainPowerEnergy 1 u τ) =
      fun τ => intervalDomain.integral (u τ) := by
    funext τ
    exact powerEnergy_one_eq_mass u τ
  rw [hfun] at hpow
  exact hpow.differentiableAt.hasDerivAt
/-- Exact mass ODE for the faithful `u^m` flux. -/
theorem mass_derivative_eq_logistic
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomain.integral (u τ)) t =
      p.a * intervalDomain.integral (u t) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) := by
  have henergy := weightedLpEnergy_identity
    (p := p) (T := T) (t := t) (pExp := (1 : ℝ))
    (u := u) (v := v) (by norm_num) hsol ht0 htT
  have hfun : (fun τ => intervalDomainLpEnergy 1 u τ) =ᶠ[𝓝 t]
      fun τ => intervalDomain.integral (u τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with τ hτ
    unfold intervalDomainLpEnergy intervalDomain intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hpos : 0 < u τ ⟨y, hy⟩ := u_pos hsol hτ.1 hτ.2 ⟨y, hy⟩
    simp [intervalDomainLift, hy, abs_of_pos hpos]
  rw [hfun.deriv_eq] at henergy
  simp only [one_div, sub_self, zero_mul, add_zero,
    Real.rpow_one] at henergy
  linarith
/-- Exact `HasDerivAt` form of the logistic mass balance. -/
theorem mass_logistic_hasDerivAt
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (p.a * intervalDomain.integral (u t) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (1 + p.α))) t := by
  convert mass_hasDerivAt hsol ht0 htT using 1
  exact (mass_derivative_eq_logistic hsol ht0 htT).symm
theorem lift_continuousOn_Icc_of_continuous
    {f : intervalDomainPoint → ℝ} (hf : Continuous f) :
    ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext ⟨y, hy⟩
    simp only [Set.domRestrict_apply, intervalDomainLift]
    split_ifs
    exact congr_arg f (Subtype.ext rfl)
  rw [heq]
  exact hf
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
/-- The initial sup-norm trace implies convergence of the mass to its initial
value. -/
theorem mass_tendsto_initial
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T →
      |intervalDomain.integral (u t) - intervalDomain.integral u₀| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := htrace ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht0 htδ htT
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hu_cont := solution_lift_continuousOn_Icc hsol ht
  have hu₀_adm :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)) ∧
        Continuous u₀ := by
    simpa [intervalDomainM] using hu₀.admissible
  have hu0_cont := lift_continuousOn_Icc_of_continuous hu₀_adm.2
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hu_cont
  have hu0_int : IntervalIntegrable (intervalDomainLift u₀) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hu0_cont
  have hbdd_diff := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ht) hu₀_adm.1
  have hle := Chemotaxis.Paper2.intervalDomain_integral_abs_sub_le_supNorm
    (f := u t) (g := u₀) hu_int hu0_int hbdd_diff
  exact lt_of_le_of_lt hle (by
    simpa [intervalDomainM, intervalDomain] using hδ t ht0 htδ)
/-- Jensen on the unit interval for the positive solution slice. -/
theorem mass_jensen
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    (intervalDomain.integral (u t)) ^ (1 + p.α) ≤
      intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) := by
  let f : ℝ → ℝ := intervalDomainLift (u t)
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    simpa [f] using solution_lift_continuousOn_Icc hsol ht
  have hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
    intro x hx
    simpa [f] using solution_lift_pos_Icc hsol ht x hx
  have hpone : (1 : ℝ) ≤ 1 + p.α := by linarith [p.hα]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun x : ℝ => x ^ (1 + p.α)) := convexOn_rpow hpone
  have hcontpow : ContinuousOn (fun x : ℝ => x ^ (1 + p.α))
      (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by linarith [p.hα] : 0 ≤ 1 + p.α)).continuousOn
  have hfs : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      f x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx =>
      (hfpos x ⟨le_of_lt hx.1, hx.2⟩).le
  have hfi_on : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume :=
    hfcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpowcont_Icc : ContinuousOn (fun x => f x ^ (1 + p.α))
      (Set.Icc (0 : ℝ) 1) :=
    hfcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hfpos x hx)))
  have hgi_on : IntegrableOn ((fun x : ℝ => x ^ (1 + p.α)) ∘ f)
      (Set.Ioc (0 : ℝ) 1) volume := by
    change IntegrableOn (fun x => f x ^ (1 + p.α)) (Set.Ioc (0 : ℝ) 1) volume
    exact hpowcont_Icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hJ := hconv.map_set_average_le (μ := volume)
    (t := Set.Ioc (0 : ℝ) 1) hcontpow isClosed_Ici
    (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc])
    hfs hfi_on hgi_on
  have hμ : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioc]
    norm_num
  have hAvg_f :
      (⨍ x in Set.Ioc (0 : ℝ) 1, f x ∂volume) =
        ∫ x in (0 : ℝ)..1, f x := by
    rw [MeasureTheory.setAverage_eq, hμ]
    simp [intervalIntegral.integral_of_le zero_le_one]
  have hAvg_pow :
      (⨍ x in Set.Ioc (0 : ℝ) 1, f x ^ (1 + p.α) ∂volume) =
        ∫ x in (0 : ℝ)..1, f x ^ (1 + p.α) := by
    rw [MeasureTheory.setAverage_eq, hμ]
    simp [intervalIntegral.integral_of_le zero_le_one]
  rw [hAvg_f, hAvg_pow] at hJ
  have hpow_int_eq :
      (∫ x in (0 : ℝ)..1, f x ^ (1 + p.α)) =
        intervalDomainIntegral (fun x => (u t x) ^ (1 + p.α)) := by
    unfold intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp [f, intervalDomainLift, hx]
  change (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x) ^ (1 + p.α) ≤
    intervalDomainIntegral (fun x => (u t x) ^ (1 + p.α))
  rwa [hpow_int_eq] at hJ
theorem mass_pos
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    0 < intervalDomain.integral (u t) := by
  unfold intervalDomain intervalDomainIntegral
  exact intervalIntegral.integral_pos (by norm_num)
    (solution_lift_continuousOn_Icc hsol ht)
    (fun y hy => (solution_lift_pos_Icc hsol ht y
      ⟨le_of_lt hy.1, hy.2⟩).le)
    ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩,
      solution_lift_pos_Icc hsol ht ((1 : ℝ) / 2)
        ⟨by norm_num, by norm_num⟩⟩
/-- Jensen turns the exact mass ODE into the scalar logistic inequality. -/
theorem mass_derivative_le_logistic
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomain.integral (u τ)) t ≤
      intervalDomain.integral (u t) *
        (p.a - p.b * (intervalDomain.integral (u t)) ^ p.α) := by
  let M : ℝ := intervalDomain.integral (u t)
  let P : ℝ := intervalDomain.integral (fun x => (u t x) ^ (1 + p.α))
  have hJ : M ^ (1 + p.α) ≤ P := by
    simpa [M, P] using mass_jensen hsol ⟨ht0, htT⟩
  have hMpos : 0 < M := by simpa [M] using mass_pos hsol ⟨ht0, htT⟩
  have hpow : M ^ (1 + p.α) = M * M ^ p.α := by
    rw [Real.rpow_add hMpos, Real.rpow_one]
  have hder := mass_derivative_eq_logistic hsol ht0 htT
  change deriv (fun τ => intervalDomain.integral (u τ)) t ≤
    M * (p.a - p.b * M ^ p.α)
  rw [hder]
  have hmul := mul_le_mul_of_nonneg_left hJ p.hb
  rw [hpow] at hmul
  nlinarith
theorem massThreshold_nonneg (p : CM2Params) : 0 ≤ massThreshold p :=
  Real.rpow_nonneg (div_nonneg p.ha p.hb) _
theorem mass_le_initial_of_a_eq_b_eq_zero
    {p : CM2Params} {T t : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (ha : p.a = 0) (hb : p.b = 0)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (u t) ≤ intervalDomain.integral u₀ := by
  let M : ℝ → ℝ := fun s => intervalDomain.integral (u s)
  have hdiff : DifferentiableOn ℝ M (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact (mass_hasDerivAt hsol hs.1 hs.2).differentiableAt.differentiableWithinAt
  have hderiv_zero : ∀ s ∈ Set.Ioo (0 : ℝ) T, deriv M s = 0 := by
    intro s hs
    simpa [M, ha, hb] using mass_derivative_eq_logistic hsol hs.1 hs.2
  have hconst : ∀ s₁ ∈ Set.Ioo (0 : ℝ) T, ∀ s₂ ∈ Set.Ioo (0 : ℝ) T,
      M s₁ = M s₂ := fun s₁ hs₁ s₂ hs₂ =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hderiv_zero hs₁ hs₂
  have hinit := mass_tendsto_initial hu₀ hsol htrace
  have hlt : ∀ ε > 0, M t < intervalDomain.integral u₀ + ε := by
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hinit ε hε
    let s := min (δ / 2) (T / 2)
    have hs0 : 0 < s := lt_min (by linarith) (by linarith [hsol.T_pos])
    have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsT : s < T := lt_of_le_of_lt (min_le_right _ _) (by linarith [hsol.T_pos])
    rw [hconst t ⟨ht0, htT⟩ s ⟨hs0, hsT⟩]
    have habs := hδ s hs0 hsδ hsT
    linarith [(abs_sub_lt_iff.mp habs).1]
  by_contra hnot
  push Not at hnot
  have hε : 0 < M t - intervalDomain.integral u₀ := by linarith
  linarith [hlt _ hε]
theorem mass_le_max_initial_threshold_of_b_pos
    {p : CM2Params} {T t : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (u t) ≤
      max (intervalDomain.integral u₀) (massThreshold p) := by
  let M : ℝ → ℝ := fun s => intervalDomain.integral (u s)
  let K : ℝ := massThreshold p
  by_cases hle : M t ≤ K
  · exact hle.trans (le_max_right _ _)
  push Not at hle
  have hKnonneg : 0 ≤ K := by simpa [K] using massThreshold_nonneg p
  have hMcont : ContinuousOn M (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact (mass_hasDerivAt hsol hs.1 hs.2).continuousAt.continuousWithinAt
  have hderiv_nonpos : ∀ s ∈ Set.Ioo (0 : ℝ) T, K < M s →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d s := by
    intro s hs hKs
    have hMpos : 0 < M s := lt_of_le_of_lt hKnonneg hKs
    have hαne : p.α ≠ 0 := ne_of_gt p.hα
    have hKpow : K ^ p.α = p.a / p.b := by
      dsimp [K, massThreshold]
      rw [← Real.rpow_mul (div_nonneg p.ha p.hb),
        one_div_mul_cancel hαne, Real.rpow_one]
    have hMpow : p.a / p.b < (M s) ^ p.α := by
      have hraw := Real.rpow_lt_rpow hKnonneg hKs p.hα
      rwa [hKpow] at hraw
    have hab : p.a < p.b * (M s) ^ p.α := by
      have hmul := mul_lt_mul_of_pos_left hMpow hb
      rwa [mul_div_cancel₀ _ (ne_of_gt hb)] at hmul
    have hlogneg : M s * (p.a - p.b * (M s) ^ p.α) < 0 :=
      mul_neg_of_pos_of_neg hMpos (by linarith)
    let d := p.a * M s - p.b *
      intervalDomain.integral (fun x => (u s x) ^ (1 + p.α))
    refine ⟨d, ?_, ?_⟩
    · calc
        d = deriv (fun τ => intervalDomain.integral (u τ)) s := by
          dsimp [d, M]
          exact (mass_derivative_eq_logistic hsol hs.1 hs.2).symm
        _ ≤ M s * (p.a - p.b * (M s) ^ p.α) := by
          simpa [M] using mass_derivative_le_logistic hsol hs.1 hs.2
        _ ≤ 0 := le_of_lt hlogneg
    · simpa [M, d] using mass_logistic_hasDerivAt hsol hs.1 hs.2
  have habove : ∀ s ∈ Set.Ioc (0 : ℝ) t, K < M s :=
    threshold_persists_below_of_hasDerivAt_nonpos
      ht0 htT hMcont hderiv_nonpos hle
  have hantitone : ∀ s ∈ Set.Ioc (0 : ℝ) t, M t ≤ M s := by
    intro s hs
    have hsub : Set.Icc s t ⊆ Set.Ioo (0 : ℝ) T := fun z hz =>
      ⟨lt_of_lt_of_le hs.1 hz.1, lt_of_le_of_lt hz.2 htT⟩
    have hcont : ContinuousOn M (Set.Icc s t) := hMcont.mono hsub
    have hdiff : DifferentiableOn ℝ M (interior (Set.Icc s t)) := by
      intro z hz
      rw [interior_Icc] at hz
      exact (mass_hasDerivAt hsol
        (lt_trans hs.1 hz.1) (lt_trans hz.2 htT)).differentiableAt.differentiableWithinAt
    have hder : ∀ z ∈ interior (Set.Icc s t), deriv M z ≤ 0 := by
      intro z hz
      rw [interior_Icc] at hz
      have hzT : z ∈ Set.Ioo (0 : ℝ) T :=
        ⟨lt_trans hs.1 hz.1, lt_trans hz.2 htT⟩
      have hzIoc : z ∈ Set.Ioc (0 : ℝ) t :=
        ⟨lt_trans hs.1 hz.1, hz.2.le⟩
      obtain ⟨d, hd, hD⟩ := hderiv_nonpos z hzT (habove z hzIoc)
      calc
        deriv M z = d := hD.deriv
        _ ≤ 0 := hd
    have hanti : AntitoneOn M (Set.Icc s t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff hder
    exact hanti (Set.left_mem_Icc.mpr hs.2) (Set.right_mem_Icc.mpr hs.2) hs.2
  have hinit := mass_tendsto_initial hu₀ hsol htrace
  have hMle : M t ≤ intervalDomain.integral u₀ := by
    have hlt : ∀ ε > 0, M t < intervalDomain.integral u₀ + ε := by
      intro ε hε
      obtain ⟨δ, hδpos, hδ⟩ := hinit ε hε
      let s := min (δ / 2) (t / 2)
      have hs0 : 0 < s := lt_min (by linarith) (by linarith)
      have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hst : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have h1 := hantitone s ⟨hs0, hst.le⟩
      have h2 := hδ s hs0 hsδ (lt_trans hst htT)
      linarith [(abs_sub_lt_iff.mp h2).1]
    by_contra hnot
    push Not at hnot
    have hε : 0 < M t - intervalDomain.integral u₀ := by linarith
    linarith [hlt _ hε]
  exact hMle.trans (le_max_left _ _)
theorem uniformMassBoundConstant_nonneg
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) :
    0 ≤ uniformMassBoundConstant p u₀ := by
  exact (abs_nonneg _).trans (le_max_left _ _)
/-- The same explicit mass constant works on every finite restriction of a
solution.  In particular, the witness does not depend on the horizon `T`. -/
theorem mass_le_uniformMassBoundConstant_of_guard
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∀ t, 0 < t → t < T →
      intervalDomain.integral (u t) ≤ uniformMassBoundConstant p u₀ := by
  intro t ht0 htT
  have htarget : max (intervalDomain.integral u₀) (massThreshold p) ≤
      uniformMassBoundConstant p u₀ :=
    max_le_max (le_abs_self _) le_rfl
  by_cases hbpos : 0 < p.b
  · exact (mass_le_max_initial_threshold_of_b_pos hbpos hu₀ hsol htrace ht0 htT).trans
      htarget
  · have hbzero : p.b = 0 := le_antisymm (le_of_not_gt hbpos) p.hb
    have hazero : p.a = 0 := hguard.resolve_right hbpos
    exact (mass_le_initial_of_a_eq_b_eq_zero hazero hbzero hu₀ hsol htrace ht0 htT).trans
      ((le_abs_self _).trans (le_max_left _ _))
/-- Uniform mass bound under the corrected theorem guard. -/
theorem uniform_mass_bound_of_guard
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 < t → t < T →
      intervalDomain.integral (u t) ≤ C := by
  exact ⟨uniformMassBoundConstant p u₀,
    uniformMassBoundConstant_nonneg p u₀,
    mass_le_uniformMassBoundConstant_of_guard hguard hu₀ hsol htrace⟩
end
end Chemotaxis.Paper2.IntervalDomainM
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
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem descentVGradient_intervalIntegrable
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ r *
        |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU := solution_lift_continuousOn_Icc hsol ht
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((hU.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
    (hdV.abs.pow 2)).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx]))))
theorem descentMixed_intervalIntegrable
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (r - 1) *
        |deriv (intervalDomainLift (u t)) x| *
        |deriv (intervalDomainLift (v t)) x| *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hU := hU2.continuousOn
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdU := (deriv_lift_contDiffOn_one_Icc hU2
    (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((((hU.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU.abs).mul hdV.abs).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx])))))
theorem descentVGradient_nonneg_of_solution
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ descentVGradient r eta u v t := by
  unfold descentVGradient
  exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
    mul_nonneg
      (mul_nonneg (Real.rpow_nonneg
        (lift_u_pos_Icc hsol ht0 htT x hx).le r) (sq_nonneg _))
      (Real.rpow_nonneg (by
        have hv := lift_v_nonneg_Icc hsol ht0 htT x hx
        linarith) _))
theorem descent_pointwise_young
    {U UX VX B C eps pExp r beta : ℝ}
    (hU : 0 < U) (hB : 0 < B) (heps : 0 < eps) :
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) ≤
      eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
  let X := U ^ ((pExp - 2) / 2) * |UX|
  let Y := C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)
  have hyoung : X * Y ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := by
    have h4 : 0 < 4 * eps := by positivity
    have hsquare : 0 ≤ (2 * eps * X - Y) ^ 2 / (4 * eps) := by positivity
    have hid : eps * X ^ 2 + Y ^ 2 / (4 * eps) - X * Y =
        (2 * eps * X - Y) ^ 2 / (4 * eps) := by
      field_simp
      ring
    linarith
  have hXY : X * Y = C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) := by
    dsimp [X, Y]
    have hp : U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2) = U ^ (r - 1) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    rw [show U ^ ((pExp - 2) / 2) * |UX| *
        (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) =
      C * (U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2)) *
        |UX| * |VX| * B ^ (-beta) by ring, hp]
    ring
  have hX2 : X ^ 2 = U ^ (pExp - 2) * |UX| ^ 2 := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_mul_natCast hU.le ((pExp - 2) / 2) 2]
    congr 1
    ring_nf
  have hY2 : Y ^ 2 / (4 * eps) =
      (C ^ 2 / (4 * eps)) *
        (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
    dsimp [Y]
    have hUpow : (U ^ (r - pExp / 2)) ^ (2 : ℕ) = U ^ (2 * r - pExp) := by
      rw [← Real.rpow_mul_natCast hU.le]
      congr 1
      ring
    have hBpow : (B ^ (-beta)) ^ (2 : ℕ) = B ^ (-(2 * beta)) := by
      rw [← Real.rpow_mul_natCast hB.le]
      congr 1
      ring
    rw [show (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) ^ 2 =
      C ^ 2 * (U ^ (r - pExp / 2)) ^ 2 * |VX| ^ 2 *
        (B ^ (-beta)) ^ 2 by ring, hUpow, hBpow]
    ring
  calc
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) = X * Y := hXY.symm
    _ ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := hyoung
    _ = eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
      rw [hX2, hY2]
theorem descentMixed_young_beta
    {p : CM2Params} {T t pExp r C eps beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r beta u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * beta) u v t := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hDint : IntervalIntegrable (fun x =>
      U x ^ (pExp - 2) * |deriv U x| ^ 2) volume 0 1 := by
    have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have hdU := (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul (hdU.abs.pow 2)
  have hMixInt := descentMixed_intervalIntegrable
    (r := r) (beta := beta) hsol ht0 htT
  have hIInt := descentVGradient_intervalIntegrable
    (r := 2 * r - pExp) (eta := 2 * beta) hsol ht0 htT
  unfold descentMixed descentVGradient
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hright : IntervalIntegrable (fun x =>
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta)))) volume 0 1 :=
    (hDint.const_mul eps).add (hIInt.const_mul (C ^ 2 / (4 * eps)))
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      C * (U x ^ (r - 1) * |deriv U x| * |deriv V x| *
        (1 + V x) ^ (-beta)) ≤
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta))) := by
    intro x hx
    simpa [mul_assoc] using descent_pointwise_young
      (U := U x) (UX := deriv U x) (VX := deriv V x) (B := 1 + V x)
      (C := C) (eps := eps) (pExp := pExp) (r := r) (beta := beta)
      (hUpos x hx) (by linarith [hVnonneg x hx]) heps
  calc
    _ ≤ ∫ x in (0 : ℝ)..1,
        eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
          (C ^ 2 / (4 * eps)) *
            (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
              (1 + V x) ^ (-(2 * beta))) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hMixInt.const_mul C) hright hpoint
    _ = _ := by
      rw [intervalIntegral.integral_add (hDint.const_mul eps)
        (hIInt.const_mul (C ^ 2 / (4 * eps)))]
theorem descentMixed_young
    {p : CM2Params} {T t pExp r C eps : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r p.β u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * p.β) u v t := by
  exact descentMixed_young_beta hsol ht0 htT heps
theorem signedCross_abs_le_descentMixed
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    |lpSignedCrossIntegralM p pExp u v t| ≤
      descentMixed (pExp + p.m - 1) p.β u v t := by
  unfold lpSignedCrossIntegralM descentMixed
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  calc
    |∫ x in (0 : ℝ)..1,
        U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| ≤
      ∫ x in (0 : ℝ)..1,
        |U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ = ∫ x in (0 : ℝ)..1,
        U x ^ (pExp + p.m - 1 - 1) * |deriv U x| * |deriv V x| *
          (1 + V x) ^ (-p.β) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hB : 0 < 1 + V x := by linarith [hVnonneg x hx]
      change |U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| =
        U x ^ (pExp + p.m - 1 - 1) * |deriv U x| * |deriv V x| *
          (1 + V x) ^ (-p.β)
      rw [abs_div, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hUpos x hx).le _),
        abs_of_pos (Real.rpow_pos_of_pos hB _),
        Real.rpow_neg hB.le]
      simp only [div_eq_mul_inv]
      dsimp [U]
      ring_nf
    _ = _ := by rfl
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem lpEnergy_eq_lift_power_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy q u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ q := by
  rw [intervalDomainLpEnergy_eq_powerEnergy_of_pos
    (fun x => u_pos hsol ht0 htT x)]
  rfl
theorem weightedDissipation_eq_lift
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainLpWeightedGradientDissipation q u t =
      ∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (q - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2 := by
  unfold intervalDomainLpWeightedGradientDissipation
  unfold intervalDomain intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp [intervalDomainLift, intervalDomainGradNorm, hx, sq_abs]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
/-- The first Young estimate in the critical weighted energy identity. -/
theorem critical_energy_cross_young
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hm : p.m = 1) (hp : 1 < pExp) (hchi : 0 < p.χ₀) :
    p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
      (pExp - 1) / 2 *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (pExp - 2) *
              |deriv (intervalDomainLift (u t)) x| ^ 2) +
        ((pExp - 1) * p.χ₀ ^ 2 / 2) *
          descentVGradient pExp (2 * p.β) u v t := by
  let C : ℝ := p.χ₀ * (pExp - 1)
  let eps : ℝ := (pExp - 1) / 2
  have hp1 : 0 < pExp - 1 := sub_pos.mpr hp
  have hC : 0 < C := mul_pos hchi hp1
  have heps : 0 < eps := div_pos hp1 (by norm_num)
  have habs := signedCross_abs_le_descentMixed
    (p := p) (T := T) (t := t) (pExp := pExp) (u := u) (v := v)
      hsol ht0 htT
  have hcross : lpSignedCrossIntegralM p pExp u v t ≤
      descentMixed pExp p.β u v t := by
    calc
      lpSignedCrossIntegralM p pExp u v t ≤
          |lpSignedCrossIntegralM p pExp u v t| := le_abs_self _
      _ ≤ descentMixed (pExp + p.m - 1) p.β u v t := habs
      _ = descentMixed pExp p.β u v t := by
        rw [hm]
        congr 2
        ring
  have hyoung := descentMixed_young
    (p := p) (T := T) (t := t) (pExp := pExp) (r := pExp)
      (C := C) (eps := eps) (u := u) (v := v) hsol ht0 htT heps
  have hmain : C * lpSignedCrossIntegralM p pExp u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient pExp (2 * p.β) u v t := by
    calc
      C * lpSignedCrossIntegralM p pExp u v t ≤
          C * descentMixed pExp p.β u v t :=
        mul_le_mul_of_nonneg_left hcross hC.le
      _ ≤ _ := by
        convert hyoung using 1; ring_nf
  have hk : C ^ 2 / (4 * eps) = (pExp - 1) * p.χ₀ ^ 2 / 2 := by
    dsimp [C, eps]
    field_simp [ne_of_gt hp1]
    ring
  dsimp [C, eps] at hmain ⊢
  rw [hk] at hmain
  exact hmain
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T pExp : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hp : 1 < pExp)
    (hupper : p.χ₀ < (2 * p.β - 1) / pExp) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t < T →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpEnergy pExp u t ≤ K := by
  let eta : ℝ := 2 * p.β - 1
  let D : ℝ := (pExp - 1) / 2
  let Acoef : ℝ := (pExp - 1) * p.χ₀ * eta / pExp
  let Bcoef : ℝ := (pExp - 1) * p.χ₀ ^ 2 / 2
  let Hcoef : ℝ := Acoef - Bcoef
  let cY : ℝ := (pExp - 1) * p.χ₀ * p.μ / pExp
  let theta : ℝ := Bcoef / Hcoef
  let delta : ℝ := D * (1 - theta)
  have hp0 : 0 < pExp := lt_trans zero_lt_one hp
  have hp1 : 0 < pExp - 1 := sub_pos.mpr hp
  have heta : 0 < eta := by dsimp [eta]; linarith
  have hD : 0 < D := div_pos hp1 (by norm_num)
  have hBcoef : 0 < Bcoef := by
    dsimp [Bcoef]
    positivity
  have hgap : 0 < Hcoef - Bcoef := by
    have hsmall : 0 < eta / pExp - p.χ₀ := by
      dsimp [eta] at hupper ⊢
      linarith
    have heq : Hcoef - Bcoef =
        (pExp - 1) * p.χ₀ * (eta / pExp - p.χ₀) := by
      dsimp [Hcoef, Acoef, Bcoef]
      ring
    rw [heq]
    positivity
  have hHcoef : 0 < Hcoef := lt_trans hBcoef (sub_pos.mp hgap)
  have htheta : 0 < theta := div_pos hBcoef hHcoef
  have htheta1 : theta < 1 := by
    rw [div_lt_one hHcoef]
    linarith
  have hdelta : 0 < delta :=
    mul_pos hD (sub_pos.mpr htheta1)
  have hcY : 0 ≤ cY := by
    dsimp [cY]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hp1.le hchi.le) p.hμ.le) hp0.le
  obtain ⟨Cmass, hCmass, hmass⟩ :=
    uniform_mass_bound_of_guard hguard hu₀ hsol htrace
  let Bmain : ℝ := p.a + cY + 1
  have hBmain : 0 < Bmain := by
    dsimp [Bmain]
    linarith [p.ha, hcY]
  obtain ⟨Cagmon, hCagmon, hagmon⟩ :=
    unitIntervalPositiveAgmonInterpolation pExp hp (delta / Bmain)
      (div_pos hdelta hBmain)
  let K : ℝ := Bmain * Cagmon * Cmass ^ pExp
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg hBmain.le hCagmon.le)
      (Real.rpow_nonneg hCmass _)
  refine ⟨K, hK, ?_⟩
  intro t ht0 htT
  let Y : ℝ := intervalDomainLpEnergy pExp u t
  let G : ℝ := intervalDomainLpWeightedGradientDissipation pExp u t
  let J : ℝ := descentVGradient pExp (2 * p.β) u v t
  let Z : ℝ := intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α))
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hYeq : Y = ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ pExp := by
    dsimp [Y]
    exact lpEnergy_eq_lift_power_of_solution hsol ht0 htT
  have hGeq : G = ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ (pExp - 2) *
        |deriv (intervalDomainLift (u t)) x| ^ 2 := by
    dsimp [G]
    exact weightedDissipation_eq_lift pExp u t
  have hYdomain : Y =
      intervalDomain.integral (fun x => (u t x) ^ pExp) := by
    rw [hYeq]
    exact (intervalDomain_integral_rpow_eq_lift_integral
      (q := pExp) (f := u t)).symm
  have hYnonneg : 0 ≤ Y := by
    rw [hYeq]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      Real.rpow_nonneg (solution_lift_pos_Icc hsol ht x hx).le _)
  have hGnonneg : 0 ≤ G := by
    rw [hGeq]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg
        (Real.rpow_nonneg (solution_lift_pos_Icc hsol ht x hx).le _)
        (sq_nonneg _))
  have hJnonneg : 0 ≤ J := by
    dsimp [J]
    exact descentVGradient_nonneg_of_solution hsol ht0 htT
  have hZnonneg : 0 ≤ Z := by
    dsimp [Z]
    unfold intervalDomain intervalDomainIntegral
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => by
      simp only [intervalDomainLift, hx, dif_pos]
      exact Real.rpow_nonneg (u_pos hsol ht0 htT ⟨x, hx⟩).le _)
  have hell := critical_elliptic_gradient_control
    (p := p) (T := T) (t := t) (pExp := pExp) (u := u) (v := v)
      hsol ht0 htT hbeta hp hchi
  dsimp only at hell
  rw [← hGeq, ← hYeq] at hell
  change Hcoef * J ≤ D * G + cY * Y at hell
  have hthetaH : theta * Hcoef = Bcoef := by
    dsimp [theta]
    field_simp [ne_of_gt hHcoef]
  have hBJ : Bcoef * J ≤ theta * D * G + cY * Y := by
    have hmul := mul_le_mul_of_nonneg_left hell htheta.le
    have htheta_le : theta ≤ 1 := htheta1.le
    have hcYY : 0 ≤ cY * Y := mul_nonneg hcY hYnonneg
    calc
      Bcoef * J = theta * (Hcoef * J) := by rw [← hthetaH]; ring
      _ ≤ theta * (D * G + cY * Y) := hmul
      _ = theta * D * G + theta * (cY * Y) := by ring
      _ ≤ theta * D * G + cY * Y := by
        have hthetaCY : theta * (cY * Y) ≤ cY * Y := by
          simpa using mul_le_mul_of_nonneg_right htheta_le hcYY
        linarith
  have hcross := critical_energy_cross_young
    (p := p) (T := T) (t := t) (pExp := pExp) (u := u) (v := v)
      hsol ht0 htT hm hp hchi
  rw [← hGeq] at hcross
  change p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
      D * G + Bcoef * J at hcross
  have henergy := weightedLpEnergy_identity
    (p := p) (T := T) (t := t) (pExp := pExp)
      (u := u) (v := v) (ne_of_gt hp0) hsol ht0 htT
  rw [← hYdomain] at henergy
  change (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
      (pExp - 1) * G + p.b * Z =
        p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
          p.a * Y at henergy
  have hbZ : 0 ≤ p.b * Z := mul_nonneg p.hb hZnonneg
  have hpre :
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        delta * G ≤ (p.a + cY) * Y := by
    dsimp [delta]
    dsimp [D] at hcross hBJ ⊢
    nlinarith
  have hmass_t : intervalDomain.integral (u t) ≤ Cmass :=
    hmass t ht0 htT
  have hmass_nonneg : 0 ≤ intervalDomain.integral (u t) :=
    (mass_pos hsol ht).le
  have hmass_pow : (intervalDomain.integral (u t)) ^ pExp ≤
      Cmass ^ pExp :=
    Real.rpow_le_rpow hmass_nonneg hmass_t hp0.le
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hag := hagmon (u t) (fun x => u_pos hsol ht0 htT x) hC2
  have hag' : Y ≤ (delta / Bmain) * G +
      Cagmon * (intervalDomain.integral (u t)) ^ pExp := by
    rw [hYdomain]
    simpa [G, intervalDomainLpWeightedGradientDissipation] using hag
  have habsorb : Bmain * Y ≤ delta * G +
      Bmain * Cagmon * Cmass ^ pExp := by
    have hmul := mul_le_mul_of_nonneg_left hag' hBmain.le
    have hpowmul := mul_le_mul_of_nonneg_left hmass_pow
      (mul_nonneg hBmain.le hCagmon.le)
    calc
      Bmain * Y ≤ Bmain * ((delta / Bmain) * G +
          Cagmon * (intervalDomain.integral (u t)) ^ pExp) := hmul
      _ = delta * G +
          Bmain * Cagmon * (intervalDomain.integral (u t)) ^ pExp := by
        field_simp [ne_of_gt hBmain]
      _ ≤ delta * G + Bmain * Cagmon * Cmass ^ pExp := by
        linarith
  dsimp [Y] at hpre habsorb ⊢
  dsimp [K, Bmain]
  nlinarith
