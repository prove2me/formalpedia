-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_chiNonpos_eventually_mass_ge_capacity_sub
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:45.957877+00:00
-- url     : https://prove2.me/submissions/57fe67fe-0028-4cd1-a70d-a8bfaaca6899

import Definitions.hex_fb.hex_de.Def_Chemotaxis_Paper2_IntervalChiNegTrajBanach
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
import Definitions.hex_dd.hex_c8.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildHolderBootstrap
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_a6.hex_49.Def_Chemotaxis_Paper3_IntervalDomainNegativeSensitivityMassConvergence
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
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_e8.hex_0b.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
import Theorems.hex_96.hex_21.Thm_Chemotaxis_Paper3_intervalDomainM_logisticReaction_coercive_of_mass_gap_holder
import Theorems.hex_da.hex_7c.Thm_Chemotaxis_Paper3_interval_holder_mass_lower_of_sSup_ge_half

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For a nonnegative profile the abstract sup-norm equals the spatial `sSup`
of the lift over `[0,1]`. -/
theorem supNorm_eq_sSup_lift_image {f : intervalDomainPoint → ℝ}
    (hf : ∀ p, 0 ≤ f p) :
    intervalDomainSupNorm f
      = sSup ((fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1) := by
  have hset : Set.range (fun x : intervalDomainPoint => |f x|)
      = (fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1 := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, by simp [intervalDomainLift, abs_of_nonneg (hf q)]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp [intervalDomainLift, hx, abs_of_nonneg (hf ⟨x, hx⟩)]⟩
  rw [intervalDomainSupNorm, hset]
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerEnergy_one_eq_mass
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainPowerEnergy 1 u t = intervalDomain.integral (u t) := by
  unfold intervalDomainPowerEnergy intervalDomain intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
end
end Chemotaxis.Paper2.IntervalDomainM
end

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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasContinuousSlices
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasContinuousSlices h (classicalRestartTrajectoryM a h u) := by
  intro r _ _
  have hfield := restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hcomp : Continuous (fun x : intervalDomainPoint =>
      restartField a h u r x.1) :=
    hfield.comp (continuous_const.prodMk continuous_subtype_val)
  have heq : (fun x : intervalDomainPoint => restartField a h u r x.1) =
      classicalRestartTrajectoryM a h u r := by
    funext x
    simp [restartField, classicalRestartTrajectoryM, clamp01_eq_self x.2,
      intervalDomainLift]
  rwa [heq] at hcomp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasJointMeasurability
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasJointMeasurability (classicalRestartTrajectoryM a h u) := by
  have hfield := (restartField_continuous hsol ha hh hahT
    u (Or.inl rfl)).measurable
  have heq : (fun q : ℝ × ℝ =>
      intervalDomainLift (classicalRestartTrajectoryM a h u q.1) q.2) =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Icc (0 : ℝ) 1 then restartField a h u q.1 q.2 else 0 := by
    funext q
    by_cases hq : q.2 ∈ Icc (0 : ℝ) 1
    · simp [intervalDomainLift, hq, classicalRestartTrajectoryM,
        restartField, clamp01_eq_self hq]
    · simp [intervalDomainLift, hq]
  unfold HasJointMeasurability
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hfield measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem restartLogisticM_eq_logisticLifted_restartTrajectoryM
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (classicalRestartTrajectoryM a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    classicalRestartTrajectoryM_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical restart candidate is the faithful general-`m` conjugate map
evaluated on the clamped relative-time trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMapM p (u a)
        (classicalRestartTrajectoryM a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMapM
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxMLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_IccM
    intro y hy
    exact restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (logisticLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_IccM
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectoryM
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The a.e. physical restart identity upgrades to pointwise equality on the
closed interval. -/
theorem intervalDomainM_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMapM p (u a)
          (classicalRestartTrajectoryM a h u) r x := by
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsol ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_IccM
    hsol ha hh hahT hr0 hrh
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 (a + r) ht).1.1.continuousOn
  have heqOn : EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    hsol ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A faithful positive classical branch has a uniform positive lower bound
and a uniform absolute upper bound on every compact positive-time slab. -/
theorem intervalDomainM_u_two_sided_on_compact
    {p : CM2Params} {T s t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ τ ∈ Icc s t, ∀ x : intervalDomainPoint,
        c ≤ u τ x ∧ |u τ x| ≤ M := by
  classical
  let K : Set (ℝ × ℝ) := Icc s t ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  have hsub : K ⊆ Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    exact ⟨⟨hs.trans_le hτ.1, hτ.2.trans_lt htT⟩, hy⟩
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (y : ℝ) => intervalDomainLift (u τ) y))
      K := (hsol.regularity.2.2.2.2.2.2.1).mono hsub
  obtain ⟨qmin, hqmin, hmin⟩ := hK.exists_isMinOn hKne hfield
  obtain ⟨qmax, hqmax, hmax⟩ := hK.exists_isMaxOn hKne hfield.abs
  set c : ℝ := intervalDomainLift (u qmin.1) qmin.2 with hcdef
  set B : ℝ := |intervalDomainLift (u qmax.1) qmax.2| with hBdef
  set M : ℝ := max c B with hMdef
  have hc : 0 < c := by
    rw [hcdef]
    exact solution_lift_pos_Icc hsol
      ⟨hs.trans_le hqmin.1.1, hqmin.1.2.trans_lt htT⟩ qmin.2 hqmin.2
  have hcM : c ≤ M := by rw [hMdef]; exact le_max_left _ _
  refine ⟨c, M, hc, hcM, ?_⟩
  intro τ hτ x
  have hz : (τ, x.1) ∈ K := ⟨hτ, x.2⟩
  have hlo : c ≤ intervalDomainLift (u τ) x.1 := by
    rw [hcdef]
    exact isMinOn_iff.mp hmin (τ, x.1) hz
  have hup : |intervalDomainLift (u τ) x.1| ≤ M := by
    have hB : |intervalDomainLift (u τ) x.1| ≤ B := by
      rw [hBdef]
      exact isMaxOn_iff.mp hmax (τ, x.1) hz
    exact hB.trans (by rw [hMdef]; exact le_max_right _ _)
  constructor
  · simpa [intervalDomainLift, x.2] using hlo
  · simpa [intervalDomainLift, x.2] using hup
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A scalar trajectory cannot cross downward below a threshold on which its
derivative is nonnegative.  This is the lower-barrier dual of the threshold
persistence lemma used for maximum estimates. -/
theorem lower_bound_of_hasDerivAt_nonneg_below_threshold
    {M : ℝ → ℝ} {a threshold : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn M (Set.Ioi (0 : ℝ)))
    (hderiv : ∀ t, a ≤ t → M t < threshold →
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt M d t) :
    ∀ t, a ≤ t → min (M a) threshold ≤ M t := by
  intro t hat
  by_contra hnot
  have hMt : M t < min (M a) threshold := lt_of_not_ge hnot
  have hMtThreshold : M t < threshold := hMt.trans_le (min_le_right _ _)
  have hatStrict : a < t := by
    rcases lt_or_eq_of_le hat with h | h
    · exact h
    · subst t
      linarith [hMt, min_le_left (M a) threshold]
  let tau : ℝ := t - a
  have htau : 0 < tau := by dsimp [tau]; linarith
  let N : ℝ → ℝ := fun r => -M (a + r)
  have hNcont : ContinuousOn N (Set.Ioo (0 : ℝ) (tau + 1)) := by
    have hshift : ContinuousOn (fun r : ℝ => a + r)
        (Set.Ioo (0 : ℝ) (tau + 1)) := Continuous.continuousOn (by fun_prop)
    exact hcont.neg.comp hshift (fun r hr => by
      change 0 < a + r
      linarith [ha, hr.1])
  have hNderiv : ∀ r ∈ Set.Ioo (0 : ℝ) (tau + 1),
      -threshold < N r →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt N d r := by
    intro r hr hNr
    have hMr : M (a + r) < threshold := by dsimp [N] at hNr; linarith
    obtain ⟨d, hd, hMd⟩ := hderiv (a + r) (by linarith [hr.1]) hMr
    have hshift : HasDerivAt (fun q : ℝ => a + q) 1 r :=
      (hasDerivAt_id r).const_add a
    have hcomp := (hMd.comp r hshift).neg
    refine ⟨-d, by linarith, ?_⟩
    have hsimpa := hcomp; simp only [Function.comp_def, mul_one, N] at hsimpa ⊢; exact hsimpa
  have hN_tau : -threshold < N tau := by
    have htEq : a + tau = t := by dsimp [tau]; ring
    dsimp [N]
    rw [htEq]
    linarith
  have hAbove := Chemotaxis.Paper2.threshold_persists_below_of_hasDerivAt_nonpos
    (M := N) (threshold := -threshold) (T := tau + 1)
    htau (by linarith) hNcont hNderiv hN_tau
  have hNcontIcc : ContinuousOn N (Set.Icc (0 : ℝ) tau) := by
    have hshift : ContinuousOn (fun r : ℝ => a + r) (Set.Icc (0 : ℝ) tau) :=
      Continuous.continuousOn (by fun_prop)
    exact hcont.neg.comp hshift (fun r hr => by
      change 0 < a + r
      linarith [ha, hr.1])
  have hdiff : DifferentiableOn ℝ N (interior (Set.Icc (0 : ℝ) tau)) := by
    intro r hr
    rw [interior_Icc] at hr
    have hrIoc : r ∈ Set.Ioc (0 : ℝ) tau := ⟨hr.1, hr.2.le⟩
    obtain ⟨d, _, hd⟩ := hNderiv r
      ⟨hr.1, lt_trans hr.2 (by linarith)⟩ (hAbove r hrIoc)
    exact hd.differentiableAt.differentiableWithinAt
  have hderNonpos : ∀ r ∈ interior (Set.Icc (0 : ℝ) tau), deriv N r ≤ 0 := by
    intro r hr
    rw [interior_Icc] at hr
    have hrIoc : r ∈ Set.Ioc (0 : ℝ) tau := ⟨hr.1, hr.2.le⟩
    obtain ⟨d, hd, hNd⟩ := hNderiv r
      ⟨hr.1, lt_trans hr.2 (by linarith)⟩ (hAbove r hrIoc)
    rw [hNd.deriv]
    exact hd
  have hanti : AntitoneOn N (Set.Icc (0 : ℝ) tau) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hNcontIcc hdiff hderNonpos
  have hcompare := hanti (Set.left_mem_Icc.mpr htau.le)
    (Set.right_mem_Icc.mpr htau.le) htau.le
  have hMa : M a ≤ M t := by
    have htEq : a + tau = t := by dsimp [tau]; ring
    dsimp [N] at hcompare
    rw [htEq] at hcompare
    simp only [add_zero] at hcompare
    linarith
  linarith [hMt, min_le_left (M a) threshold]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainNegativeMassConvergenceMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A bounded scalar trajectory with a uniformly positive derivative whenever
it is below a threshold eventually reaches that threshold and cannot cross
back below it. -/
theorem eventually_ge_of_hasDerivAt_pos_below_threshold
    {M : ℝ → ℝ} {a threshold q B : ℝ}
    (ha : 0 < a) (hq : 0 < q)
    (hcont : ContinuousOn M (Set.Ioi (0 : ℝ)))
    (hupper : ∀ t, a ≤ t → M t ≤ B)
    (hderiv : ∀ t, a ≤ t → M t < threshold →
      ∃ d : ℝ, q ≤ d ∧ HasDerivAt M d t) :
    ∃ T ≥ a, ∀ t ≥ T, threshold ≤ M t := by
  have hreach : ∃ T ≥ a, threshold ≤ M T := by
    by_contra hnone
    push Not at hnone
    have hBa : M a ≤ B := hupper a le_rfl
    let T : ℝ := a + (B - M a + 1) / q
    have hnum : 0 < B - M a + 1 := by linarith
    have haT : a < T := by
      dsimp [T]
      exact lt_add_of_pos_right a (div_pos hnum hq)
    let N : ℝ → ℝ := fun t => M t - q * t
    have hNcont : ContinuousOn N (Set.Icc a T) := by
      exact (hcont.mono (fun _t ht => lt_of_lt_of_le ha ht.1)).sub
        (continuous_const.mul continuous_id).continuousOn
    have hNdiff : DifferentiableOn ℝ N (interior (Set.Icc a T)) := by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, _hdq, hd⟩ := hderiv t ht.1.le (hnone t ht.1.le)
      exact (hd.sub ((hasDerivAt_id t).const_mul q)).differentiableAt.differentiableWithinAt
    have hNderiv : ∀ t ∈ interior (Set.Icc a T), 0 ≤ deriv N t := by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hdq, hd⟩ := hderiv t ht.1.le (hnone t ht.1.le)
      have hNd : HasDerivAt N (d - q) t := by
        have hsimpa := hd.sub ((hasDerivAt_id t).const_mul q);
        simp only [id_eq, mul_one, N] at hsimpa ⊢; exact hsimpa
      rw [hNd.deriv]
      linarith
    have hmono : MonotoneOn N (Set.Icc a T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hNcont hNdiff hNderiv
    have hcompare := hmono (Set.left_mem_Icc.mpr haT.le)
      (Set.right_mem_Icc.mpr haT.le) haT.le
    have hBT : M T ≤ B := hupper T haT.le
    dsimp [N] at hcompare
    have hqcancel : q * (T - a) = B - M a + 1 := by
      dsimp [T]
      field_simp [ne_of_gt hq]
      ring
    nlinarith
  obtain ⟨T, haT, hthreshold⟩ := hreach
  have hT : 0 < T := lt_of_lt_of_le ha haT
  have hnonnegDeriv : ∀ t, T ≤ t → M t < threshold →
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt M d t := by
    intro t ht hMt
    obtain ⟨d, hd, hMd⟩ := hderiv t (haT.trans ht) hMt
    exact ⟨d, le_trans hq.le hd, hMd⟩
  have hlower := lower_bound_of_hasDerivAt_nonneg_below_threshold
    (M := M) (a := T) (threshold := threshold) hT hcont hnonnegDeriv
  exact ⟨T, haT, fun t ht => by
    have := hlower t ht
    simpa [min_eq_right hthreshold] using this⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_abs_le_supNorm
    {f : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint ↦ |f x|)))
    (x : intervalDomainPoint) :
    |f x| ≤ intervalDomainM.supNorm f := by
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A physical restart of a faithful general-`m` classical solution admits a
positive-strip conjugate mild solution.  Its ceiling is any supplied uniform
tail ceiling; only its floor is selected from the individual compact window. -/
theorem intervalDomainM_tailRestartMildData_exists
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    {a h M : ℝ} (ha : 0 < a) (hh : 0 < h) (hM : 0 < M)
    (hub : ∀ t, a ≤ t → intervalDomainM.supNorm (u t) ≤ M) :
    ∃ D : ConjugateMildSolutionDataM p (u a),
      D.T = h ∧ D.M = M ∧ D.u = classicalRestartTrajectoryM a h u := by
  let H : ℝ := a + h + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hahH : a + h < H := by dsimp [H]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p H u v :=
    hglobal H hH
  obtain ⟨c, _B, hc, _hcB, htwo⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol ha
      (by linarith : a ≤ a + h) hahH
  have hcM : c ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    have hca : c ≤ u a x0 := (htwo a (by constructor <;> linarith) x0).1
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x0
    exact hca.trans ((le_abs_self _).trans (hpoint.trans (hub a le_rfl)))
  let w := classicalRestartTrajectoryM a h u
  refine ⟨
    { T := h
      hT := hh
      M := M
      hM := hM
      c := c
      hc := hc
      u := w
      hmild := ?_
      hbound := ?_
      hfloor := ?_
      hcont := ?_
      hmeas := ?_
      datum_bound := ?_ }, rfl, rfl, rfl⟩
  · intro r hr0 hrh x
    have hpoint := intervalDomainM_classical_bform_restart_pointwise
      hsol ha hh.le hahH hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have ht : a + r ∈ Ioo (0 : ℝ) H := by
      constructor
      · linarith
      · exact lt_of_le_of_lt (by linarith) hahH
    have hbdd := solution_slice_abs_bddAbove hsol ht
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint.trans (hub (a + r) (by linarith))
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact (htwo (a + r) (by constructor <;> linarith) x).1
  · simpa [w] using classicalRestartTrajectoryM_hasContinuousSlices
      hsol ha hh.le hahH
  · simpa [w] using classicalRestartTrajectoryM_hasJointMeasurability
      hsol ha hh.le hahH
  · intro x
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    exact (intervalDomainM_abs_le_supNorm hbdd x).trans (hub a le_rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every bounded faithful general-`m` global orbit has one common spatial
Holder modulus on its positive-time tail.  The exponent is fixed at `1/2`;
the constant is independent of the window-specific positive floor. -/
theorem intervalDomainM_globalBounded_eventual_holder
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ T M G : ℝ, 0 < T ∧ 0 < M ∧ 0 ≤ G ∧
      (∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M) ∧
      ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
        |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
  rcases huv.bounded with ⟨M₀, hM₀⟩
  rcases eventually_atTop.1 hM₀ with ⟨T₀, hT₀⟩
  let M : ℝ := max M₀ 1
  let T : ℝ := max (T₀ + 1) 2
  let G : ℝ := conjugateMildMHolderConstant p M 1 ((1 : ℝ) / 2) 1
  have hM : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hT : 0 < T :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right (T₀ + 1) 2)
  have htail : ∀ t, T ≤ t → 0 ≤ G ∧ ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
    intro t ht
    let a : ℝ := t - 1
    have ha : 0 < a := by
      dsimp [a, T] at *
      linarith [le_max_right (T₀ + 1) (2 : ℝ)]
    have hT₀a : T₀ ≤ a := by
      dsimp [a, T] at *
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    have hub : ∀ s, a ≤ s → intervalDomainM.supNorm (u s) ≤ M := by
      intro s has
      exact (hT₀ s (le_trans hT₀a has)).trans (le_max_left M₀ 1)
    obtain ⟨D, hDT, hDM, hDu⟩ :=
      intervalDomainM_tailRestartMildData_exists p huv.classical ha
        (show (0 : ℝ) < 1 by norm_num) hM hub
    have huaBound : ∀ z, |intervalDomainLift (u a) z| ≤ D.M := by
      intro z
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · simpa [intervalDomainLift, hz, hDM]
          using D.datum_bound ⟨z, hz⟩
      · simp [intervalDomainLift, hz, hDM, hM.le]
    have huaMeas : AEStronglyMeasurable
        (intervalDomainLift (u a)) (intervalMeasure 1) := by
      have hH : 0 < a + 2 := by linarith
      have hsol := huv.classical (a + 2) hH
      exact
        (Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
          (solutionSlice_continuous hsol ⟨ha, by linarith⟩)).aestronglyMeasurable
    have hlocal := conjugateMildM_positiveTime_holder_bound
      D huaBound huaMeas
        (θ := (1 : ℝ) / 2) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [hDT, hDM] at hlocal
    refine ⟨by simpa [G] using hlocal.1, ?_⟩
    intro x y
    have hslice : D.u 1 = u t := by
      rw [hDu, classicalRestartTrajectoryM_eq
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
      dsimp [a]
      congr 1
      ring
    have hxy := hlocal.2 1 ⟨le_rfl, le_rfl⟩ x y
    simpa [G, hslice] using hxy
  have hG : 0 ≤ G := (htail T le_rfl).1
  have hsup : ∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M := by
    intro t ht
    have hT₀t : T₀ ≤ t := by
      dsimp [T] at ht
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    exact (hT₀ t hT₀t).trans (le_max_left M₀ 1)
  have hholder : ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) :=
    fun t ht ↦ (htail t ht).2
  exact ⟨T, M, G, hT, hM, hG, hsup, hholder⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control by the supremum norm for a faithful slice. -/
theorem abs_lift_le_supNorm_M
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hc : Continuous (u τ) := by
    have := hcont.comp_continuous (continuous_subtype_val)
      (fun x : intervalDomainPoint => x.2)
    exact this.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have himg := isCompact_univ.image hc.abs
    rw [Set.image_univ] at himg
    exact himg.bddAbove
  change |intervalDomainLift (u τ) y| ≤ sSup _
  rw [intervalDomainLift, dif_pos hy]
  exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Mass bounded by supremum norm for a faithful `u^m` positive classical
slice. -/
theorem intervalDomainM_classicalSolution_mass_le_supNorm
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomainM.integral (u t) ≤ intervalDomainM.supNorm (u t) := by
  have hu_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu_cont
  change intervalDomainIntegral (u t) ≤ intervalDomainSupNorm (u t)
  unfold intervalDomainIntegral
  calc ∫ y in (0:ℝ)..1, intervalDomainLift (u t) y
      ≤ ∫ _y in (0:ℝ)..1, intervalDomainSupNorm (u t) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hu_int
          intervalIntegrable_const
        intro y hy
        exact le_trans (le_abs_self _) (abs_lift_le_supNorm_M hsol ht hy)
    _ = intervalDomainSupNorm (u t) := by simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every bounded positive repulsive orbit is eventually below the carrying
capacity up to any margin. -/
theorem intervalDomainM_chiNonpos_eventually_supNorm_le_capacity_add
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u t) ≤
        (p.a / p.b) ^ (1 / p.α) + ε := by
  let c : ℝ := (p.a / p.b) ^ (1 / p.α)
  let K : ℝ := p.a - p.b * ((c + ε) ^ p.α)
  have hratio : 0 ≤ p.a / p.b := div_nonneg ha.le hb.le
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hratio _
  have hcpow : c ^ p.α = p.a / p.b := by
    rw [show c = (p.a / p.b) ^ (1 / p.α) by rfl,
      ← Real.rpow_mul hratio, one_div_mul_cancel (ne_of_gt p.hα), Real.rpow_one]
  have hpow : c ^ p.α < (c + ε) ^ p.α :=
    Real.rpow_lt_rpow hc_nonneg (by linarith) p.hα
  have hdiv : p.a / p.b < (c + ε) ^ p.α := by rwa [hcpow] at hpow
  have hmul : p.a < p.b * ((c + ε) ^ p.α) := by
    simpa [mul_comm] using (div_lt_iff₀ hb).mp hdiv
  have hKneg : K < 0 := by dsimp [K]; linarith
  have hlin : Tendsto (fun t : ℝ => K * (t - 1)) atTop atBot := by
    have hbase : Tendsto (fun t : ℝ => K * t + (-K)) atTop atBot :=
      tendsto_atBot_add_const_right _ (-K)
        (tendsto_id.const_mul_atTop_of_neg hKneg)
    convert hbase using 1
    funext t; ring
  have hexp : Tendsto (fun t : ℝ => Real.exp (K * (t - 1)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
  have hdecay : Tendsto
      (fun t : ℝ => intervalDomainM.supNorm (u 1) *
        Real.exp (K * (t - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hexp)
  have hthreshold : 0 < c + ε := by linarith
  have hevlt : ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u 1) * Real.exp (K * (t - 1)) < c + ε :=
    (tendsto_order.1 hdecay).2 _ hthreshold
  filter_upwards [hevlt, eventually_ge_atTop (1 : ℝ)] with t hright ht
  by_contra hnot
  have habove : c + ε < intervalDomainM.supNorm (u t) := lt_of_not_ge hnot
  have hbound := intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
    p hχ ha hb huv hε ht (by simpa [c] using habove)
  have : intervalDomainM.supNorm (u t) ≤
      intervalDomainM.supNorm (u 1) * Real.exp (K * (t - 1)) := by
    simpa [K, c] using hbound
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Below half capacity the faithful `u^m` mass derivative is nonnegative. -/
theorem intervalDomainM_mass_hasDerivAt_nonneg_of_supNorm_lt_half_capacity
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hsup : intervalDomainM.supNorm (u t) < ((p.a / p.b) ^ (1 / p.α)) / 2) :
    ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt (fun s => intervalDomainM.integral (u s)) d t := by
  let c : ℝ := (p.a / p.b) ^ (1 / p.α)
  let rate : ℝ := p.a - p.b * ((c / 2) ^ p.α)
  have hratioPos : 0 < p.a / p.b := div_pos ha hb
  have hcPos : 0 < c := Real.rpow_pos_of_pos hratioPos _
  have hcpow : c ^ p.α = p.a / p.b := by
    rw [show c = (p.a / p.b) ^ (1 / p.α) by rfl, ← Real.rpow_mul hratioPos.le,
      one_div_mul_cancel (ne_of_gt p.hα), Real.rpow_one]
  have hhalfPow : (c / 2) ^ p.α < c ^ p.α :=
    Real.rpow_lt_rpow (by positivity) (by linarith) p.hα
  have hmul : p.b * ((c / 2) ^ p.α) < p.a := by
    have hdiv : (c / 2) ^ p.α < p.a / p.b := by rwa [← hcpow]
    simpa [mul_comm] using (lt_div_iff₀ hb).mp hdiv
  have hrate : 0 < rate := by dsimp [rate]; linarith
  let f : ℝ → ℝ := intervalDomainLift (u t)
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hfpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y :=
    fun y hy => Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht y hy
  have hfle : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y < c / 2 := by
    intro y hy
    exact lt_of_le_of_lt (le_trans (le_abs_self (f y)) (abs_lift_le_supNorm_M hsol ht hy))
      (by (exact hsup))
  have hf_int : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hfcont
  have hpowh_int : IntervalIntegrable (fun y => f y ^ (1 + p.α)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact hfcont.rpow_const (fun y hy => Or.inl (ne_of_gt (hfpos y hy)))
  let d : ℝ := p.a * intervalDomainM.integral (u t) -
    p.b * intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α))
  have hd : HasDerivAt (fun s => intervalDomainM.integral (u s)) d t := by
    exact Chemotaxis.Paper2.IntervalDomainM.mass_logistic_hasDerivAt hsol ht.1 ht.2
  refine ⟨d, ?_, hd⟩
  have hmassPos : 0 < intervalDomainM.integral (u t) :=
    Chemotaxis.Paper2.IntervalDomainM.mass_pos hsol ht
  have hu_eq : intervalDomainM.integral (u t) = ∫ y in (0:ℝ)..1, f y := rfl
  have hh_eq : intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α)) =
      ∫ y in (0:ℝ)..1, f y ^ (1 + p.α) := by
    change intervalDomainIntegral _ = _
    unfold intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hy
    simp [f, intervalDomainLift, hy]
  have hdval : d = ∫ y in (0:ℝ)..1, (p.a * f y - p.b * f y ^ (1 + p.α)) := by
    rw [show d = p.a * intervalDomainM.integral (u t) -
        p.b * intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α)) from rfl,
      hu_eq, hh_eq,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hf_int.const_mul p.a) (hpowh_int.const_mul p.b)]
  rw [hdval]
  have hpoint : ∀ y ∈ Set.Icc (0:ℝ) 1,
      rate * f y ≤ p.a * f y - p.b * f y ^ (1 + p.α) := by
    intro y hy
    have hpos := hfpos y hy
    have hmul2 : f y ^ (1 + p.α) = f y * f y ^ p.α := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hpow : f y ^ p.α ≤ (c / 2) ^ p.α :=
      Real.rpow_le_rpow hpos.le (hfle y hy).le p.hα.le
    have hcoef : rate ≤ p.a - p.b * f y ^ p.α := by
      dsimp [rate]; nlinarith [mul_le_mul_of_nonneg_left hpow hb.le]
    rw [hmul2]
    nlinarith [mul_le_mul_of_nonneg_right hcoef hpos.le]
  have hrateInt : IntervalIntegrable (fun y => rate * f y) volume 0 1 :=
    hf_int.const_mul rate
  have hrhsInt : IntervalIntegrable (fun y => p.a * f y - p.b * f y ^ (1 + p.α))
      volume 0 1 := (hf_int.const_mul p.a).sub (hpowh_int.const_mul p.b)
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hrateInt hrhsInt hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  have hleft : 0 ≤ rate * ∫ y in (0:ℝ)..1, f y := (mul_pos hrate (by rwa [← hu_eq])).le
  exact hleft.trans hmono
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete positive tail mass for every bounded faithful `u^m` global orbit
in the positive logistic regime, via the proved Hölder tail modulus. -/
theorem intervalDomainM_globalBounded_eventual_mass_pos
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ Tmass eta : ℝ, 0 < Tmass ∧ 0 < eta ∧
      ∀ t, Tmass ≤ t → eta ≤ intervalDomainM.integral (u t) := by
  obtain ⟨Th, Mh, G, hTh, _hMh, hG, _hsup, hhol⟩ :=
    intervalDomainM_globalBounded_eventual_holder p huv
  let c : ℝ := (p.a / p.b) ^ (1 / p.α)
  let ell : ℝ := min (1 / 2 : ℝ) ((c / (8 * (G + 1))) ^ 2)
  let etaGeom : ℝ := c * ell / 4
  let Tmass : ℝ := max Th 1
  have hratioPos : 0 < p.a / p.b := div_pos ha hb
  have hcPos : 0 < c := Real.rpow_pos_of_pos hratioPos _
  have hG1 : 0 < G + 1 := by linarith
  have hellPos : 0 < ell := by
    dsimp [ell]; exact lt_min (by norm_num) (by positivity)
  have hetaGeom : 0 < etaGeom := by dsimp [etaGeom]; positivity
  have hTmass : 0 < Tmass := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let Mass : ℝ → ℝ := fun t => intervalDomainM.integral (u t)
  have hMassCont : ContinuousOn Mass (Set.Ioi (0 : ℝ)) := by
    intro s hs
    change 0 < s at hs
    have hsol := huv.classical (s + 1) (by linarith)
    exact (Chemotaxis.Paper2.IntervalDomainM.mass_hasDerivAt
      hsol hs (by linarith)).continuousAt.continuousWithinAt
  have hSmallSup : ∀ s, Tmass ≤ s → Mass s < etaGeom →
      intervalDomainM.supNorm (u s) < c / 2 := by
    intro s hTs hMass
    have hsPos : 0 < s := lt_of_lt_of_le hTmass hTs
    have hsol := huv.classical (s + 1) (by linarith)
    have hsMem : s ∈ Set.Ioo (0 : ℝ) (s + 1) := ⟨hsPos, by linarith⟩
    have hcont : ContinuousOn (intervalDomainLift (u s)) (Set.Icc (0 : ℝ) 1) :=
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hsMem
    have hnonneg : ∀ x, 0 ≤ intervalDomainLift (u s) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [intervalDomainLift, dif_pos hx]
        exact (hsol.u_pos_prime hsMem.1 hsMem.2).le
      · simp [intervalDomainLift, hx]
    have hsupEq : intervalDomainM.supNorm (u s) =
        sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
      supNorm_eq_sSup_lift_image (fun q => (hsol.u_pos_prime hsMem.1 hsMem.2).le)
    by_contra hnot
    have hsupGe : c / 2 ≤ sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
      rw [← hsupEq]; exact le_of_not_gt hnot
    have hholLift : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        |intervalDomainLift (u s) x - intervalDomainLift (u s) y| ≤
          G * |x - y| ^ ((1:ℝ)/2) := by
      intro x hx y hy
      have := hhol s (le_trans (le_max_left _ _) hTs) ⟨x, hx⟩ ⟨y, hy⟩
      simpa [intervalDomainLift, hx, hy] using this
    have hgeom := interval_holder_mass_lower_of_sSup_ge_half
      hcPos hG hcont hnonneg hholLift hsupGe
    have : etaGeom ≤ Mass s := by (exact hgeom)
    linarith
  have hMassDeriv : ∀ s, Tmass ≤ s → Mass s < etaGeom →
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt Mass d s := by
    intro s hsT hSmall
    have hs : 0 < s := lt_of_lt_of_le hTmass hsT
    have hsol := huv.classical (s + 1) (by linarith)
    exact intervalDomainM_mass_hasDerivAt_nonneg_of_supNorm_lt_half_capacity
      p ha hb hsol ⟨hs, by linarith⟩ (by simpa [c] using hSmallSup s hsT hSmall)
  have hlower := lower_bound_of_hasDerivAt_nonneg_below_threshold
    (M := Mass) (a := Tmass) (threshold := etaGeom) hTmass hMassCont hMassDeriv
  have hsolMass := huv.classical (Tmass + 1) (by linarith)
  have hMassPos : 0 < Mass Tmass :=
    Chemotaxis.Paper2.IntervalDomainM.mass_pos hsolMass ⟨hTmass, by linarith⟩
  refine ⟨Tmass, min (Mass Tmass) etaGeom, hTmass, lt_min hMassPos hetaGeom,
    fun t ht => hlower t ht⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Reaction integral in the logistic mass-balance form. -/
theorem intervalDomainM_reaction_integral_eq
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomainM.integral
        (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) =
      p.a * intervalDomainM.integral (u t) -
        p.b * intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α)) := by
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y :=
    fun y hy => Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht y hy
  have hU_int : IntervalIntegrable
      (fun y => p.a * intervalDomainLift (u t) y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]; exact hUcont.const_mul p.a
  have hHcont : ContinuousOn
      (fun y => intervalDomainLift (fun x => (u t x) ^ (1 + p.α)) y) (Set.Icc (0:ℝ) 1) := by
    have hbase : ContinuousOn (fun y => intervalDomainLift (u t) y ^ (1 + p.α))
        (Set.Icc (0:ℝ) 1) :=
      hUcont.rpow_const (p := 1 + p.α) (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))
    refine hbase.congr ?_
    intro y hy
    simp [intervalDomainLift, hy]
  have hH_int : IntervalIntegrable
      (fun y => p.b * intervalDomainLift (fun x => (u t x) ^ (1 + p.α)) y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact hHcont.const_mul p.b
  have hkey : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) y =
        p.a * intervalDomainLift (u t) y -
          p.b * intervalDomainLift (fun x => (u t x) ^ (1 + p.α)) y := by
    intro y hy
    have hpos := hUpos y hy
    have e1 : intervalDomainLift (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) y
        = u t ⟨y, hy⟩ * (p.a - p.b * (u t ⟨y, hy⟩) ^ p.α) := by
      simp [intervalDomainLift, hy]
    have e2 : intervalDomainLift (u t) y = u t ⟨y, hy⟩ := by simp [intervalDomainLift, hy]
    have e3 : intervalDomainLift (fun x => (u t x) ^ (1 + p.α)) y
        = (u t ⟨y, hy⟩) ^ (1 + p.α) := by simp [intervalDomainLift, hy]
    rw [e1, e2, e3]
    have hpos' : 0 < u t ⟨y, hy⟩ := by rw [← e2]; exact hpos
    have hmul2 : (u t ⟨y, hy⟩) ^ (1 + p.α) = u t ⟨y, hy⟩ * (u t ⟨y, hy⟩) ^ p.α := by
      rw [Real.rpow_add hpos', Real.rpow_one]
    rw [hmul2]; ring
  change intervalDomainIntegral _ =
    p.a * intervalDomainIntegral (u t) -
      p.b * intervalDomainIntegral (fun x => (u t x) ^ (1 + p.α))
  unfold intervalDomainIntegral
  calc (∫ y in (0:ℝ)..1,
        intervalDomainLift (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) y)
      = ∫ y in (0:ℝ)..1, (p.a * intervalDomainLift (u t) y -
          p.b * intervalDomainLift (fun x => (u t x) ^ (1 + p.α)) y) :=
        intervalIntegral.integral_congr
          (fun y hy => hkey y (by rwa [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hy))
    _ = p.a * (∫ y in (0:ℝ)..1, intervalDomainLift (u t) y) -
          p.b * (∫ y in (0:ℝ)..1,
            intervalDomainLift (fun x => (u t x) ^ (1 + p.α)) y) := by
        rw [intervalIntegral.integral_sub hU_int hH_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {d : ℝ} (hd : 0 < d) (hdc : d < (positiveEquilibrium p ⟨ha, hb⟩).1) :
    ∀ᶠ t in atTop,
      (positiveEquilibrium p ⟨ha, hb⟩).1 - d ≤ intervalDomainM.integral (u t) := by
  let c : ℝ := (positiveEquilibrium p ⟨ha, hb⟩).1
  have hc : 0 < c := positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  obtain ⟨Th, Mh, G, hTh, _hMh, hG, _hsupH, hhol⟩ :=
    intervalDomainM_globalBounded_eventual_holder p huv
  obtain ⟨Tmass, eta, hTmass, heta, hmass⟩ :=
    intervalDomainM_globalBounded_eventual_mass_pos p ha hb huv
  obtain ⟨eps, heps, q, hq, hcoercive⟩ :=
    intervalDomainM_logisticReaction_coercive_of_mass_gap_holder
      p ha hb heta hd (by simpa [c] using hdc) hG
  obtain ⟨Tmax, hmax⟩ := eventually_atTop.1
    (intervalDomainM_chiNonpos_eventually_supNorm_le_capacity_add p hχ ha hb huv heps)
  let a₀ : ℝ := max 1 (max Th (max Tmass Tmax))
  have ha₀ : 0 < a₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hTh₀ : Th ≤ a₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTmass₀ : Tmass ≤ a₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hTmax₀ : Tmax ≤ a₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let Mass : ℝ → ℝ := fun t => intervalDomainM.integral (u t)
  have hMassCont : ContinuousOn Mass (Set.Ioi (0 : ℝ)) := by
    intro s hs
    change 0 < s at hs
    have hsol := huv.classical (s + 1) (by linarith)
    exact (Chemotaxis.Paper2.IntervalDomainM.mass_hasDerivAt
      hsol hs (by linarith)).continuousAt.continuousWithinAt
  have hMassUpper : ∀ t, a₀ ≤ t → Mass t ≤ c + eps := by
    intro t ht
    have htPos : 0 < t := lt_of_lt_of_le ha₀ ht
    have hsol := huv.classical (t + 1) (by linarith)
    have htMem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htPos, by linarith⟩
    exact (intervalDomainM_classicalSolution_mass_le_supNorm hsol htMem).trans
      (by simpa [c, positiveEquilibrium, one_div] using hmax t (hTmax₀.trans ht))
  have hMassDeriv : ∀ t, a₀ ≤ t → Mass t < c - d →
      ∃ r : ℝ, q ≤ r ∧ HasDerivAt Mass r t := by
    intro t ht hMt
    have htPos : 0 < t := lt_of_lt_of_le ha₀ ht
    have hsol := huv.classical (t + 1) (by linarith)
    have htMem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htPos, by linarith⟩
    let ft : C(intervalDomainPoint, ℝ) :=
      ⟨u t, Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsol htMem⟩
    have hft_nonneg : ∀ x, 0 ≤ ft x := fun x => (hsol.u_pos_prime htMem.1 htMem.2).le
    have hft_upper : ∀ x, ft x ≤ c + eps := by
      intro x
      have hpoint : ft x ≤ intervalDomainM.supNorm (u t) :=
        le_trans (le_abs_self (ft x))
          (by
            have := abs_lift_le_supNorm_M hsol htMem x.2
            have hsimpa := this;
            simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ContinuousMap.coe_mk,
                       ge_iff_le, ft] at hsimpa ⊢; exact hsimpa)
      exact hpoint.trans (by
        simpa [c, positiveEquilibrium, one_div] using hmax t (hTmax₀.trans ht))
    have hft_hol : ∀ x y, |ft x - ft y| ≤ G * |x.1 - y.1| ^ ((1:ℝ)/2) :=
      fun x y => hhol t (hTh₀.trans ht) x y
    have hreact : q ≤ intervalDomain.integral
        (fun x => intervalDomainLogisticReaction p (ft x)) :=
      hcoercive ft hft_nonneg hft_upper
        (by (exact hmass t (hTmass₀.trans ht)))
        (by (exact hMt.le)) hft_hol
    let r : ℝ := intervalDomainM.integral (u t) * 0 +
      (p.a * intervalDomainM.integral (u t) -
        p.b * intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α)))
    have hrDeriv : HasDerivAt Mass
        (p.a * intervalDomainM.integral (u t) -
          p.b * intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α))) t :=
      Chemotaxis.Paper2.IntervalDomainM.mass_logistic_hasDerivAt hsol htMem.1 htMem.2
    have hreactEq : intervalDomain.integral
        (fun x => intervalDomainLogisticReaction p (ft x)) =
        p.a * intervalDomainM.integral (u t) -
          p.b * intervalDomainM.integral (fun x => (u t x) ^ (1 + p.α)) :=
      intervalDomainM_reaction_integral_eq hsol htMem
    exact ⟨_, by rw [← hreactEq]; exact hreact, hrDeriv⟩
  obtain ⟨T, _haT, htail⟩ := eventually_ge_of_hasDerivAt_pos_below_threshold
    (M := Mass) (a := a₀) (threshold := c - d) (q := q) (B := c + eps)
    ha₀ hq hMassCont hMassUpper hMassDeriv
  exact eventually_atTop.2 ⟨T, fun t ht => by simpa [Mass, c] using htail t ht⟩
