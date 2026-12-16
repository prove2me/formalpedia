-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:17:55.657608+00:00
-- url     : https://prove2.me/submissions/1e3e98c6-5e9d-4add-b054-c6c70d985a3e

import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_90.hex_d3.Def_Chemotaxis_Paper2_IntervalMildSourceDecay
import Definitions.hex_e0.hex_12.Def_Chemotaxis_Paper3_IntervalDomainL2ProductBounds
import Definitions.hex_7e.hex_72.Def_Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
import Definitions.hex_74.hex_50.Def_Chemotaxis_Paper3_IntervalDomainStrongBasinEntryGeneralM
import Definitions.hex_01.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceMembershipGeneralM
import Definitions.hex_bd.hex_2a.Def_Chemotaxis_Paper3_IntervalDomainWeakH2Algebra
import Mathlib
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_97.hex_c5.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaDistance_restart_exponential_bound_of_small_generalM
import Theorems.hex_a3.hex_d1.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaRealizationBounds_of_continuous

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A finite family of strictly negative nonzero modes admits a uniform
positive gap. -/
 theorem finite_nonzero_uniform_gap
    (f : ℕ → ℝ) (hneg : ∀ n : ℕ, n ≠ 0 → f n < 0) :
    ∀ N : ℕ, ∃ rate > 0, ∀ n : ℕ, n < N → n ≠ 0 → f n ≤ -rate := by
  intro N
  induction N with
  | zero =>
      exact ⟨1, one_pos, by intro n hn; omega⟩
  | succ N ih =>
      rcases ih with ⟨rate, hrate, hfinite⟩
      by_cases hN0 : N = 0
      · refine ⟨rate, hrate, ?_⟩
        intro n hn hne
        have hn0 : n = 0 := by omega
        exact False.elim (hne hn0)
      · let nextRate : ℝ := min rate (-f N)
        have hnext : 0 < nextRate := by
          exact lt_min hrate (neg_pos.mpr (hneg N hN0))
        refine ⟨nextRate, hnext, ?_⟩
        intro n hn hne
        have hnle : n ≤ N := Nat.lt_succ_iff.mp hn
        rcases eq_or_lt_of_le hnle with hEq | hlt
        · subst n
          have hle : nextRate ≤ -f N := min_le_right _ _
          linarith
        · have hmode := hfinite n hlt hne
          have hle : nextRate ≤ rate := min_le_left _ _
          linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Modewise stability on the unit interval yields a positive uniform gap on
all nonzero modes.  This is the new linear extraction needed by the nonlinear
Duhamel argument. -/
theorem unitIntervalLinearMassSpectralGap_of_linearlyStable
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    ∃ rate > 0,
      UnitIntervalLinearMassSpectralGap p uStar vStar rate := by
  let A : ℝ :=
    p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
      (1 + vStar) ^ p.β
  have hpiSqPos : 0 < Real.pi ^ 2 :=
    sq_pos_of_ne_zero (ne_of_gt Real.pi_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|A| + 1) / (Real.pi ^ 2))
  have hAN : |A| + 1 < (N : ℝ) * Real.pi ^ 2 := by
    exact (div_lt_iff₀ hpiSqPos).mp hN
  have hNpos : 0 < N := by
    by_contra hnot
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hnot
    subst N
    norm_num at hAN
    linarith [abs_nonneg A]
  have htail :
      ∀ n : ℕ, N ≤ n →
        unitIntervalLinearizedGrowth p uStar vStar n ≤ -1 := by
    intro n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hNnMul :
        (N : ℝ) * Real.pi ^ 2 ≤ (n : ℝ) * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hNn hpiSqPos.le
    have hAn : |A| + 1 < (n : ℝ) * Real.pi ^ 2 :=
      lt_of_lt_of_le hAN hNnMul
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le hNpos hn))
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsqpi :
        (n : ℝ) * Real.pi ^ 2 ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hnsq hpiSqPos.le
    have hlambda : |A| + 1 ≤ unitIntervalNeumannSpectrum.eigenvalue n := by
      dsimp [unitIntervalNeumannSpectrum]
      exact (le_of_lt hAn).trans hsqpi
    have hsigma :=
      sigma_le_neg_lambda_add_abs_chemMultiplier p (uStar := uStar) heq.v_nonneg
        (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
    change unitIntervalLinearizedGrowth p uStar vStar n ≤ -1
    change sigma p uStar vStar
      (unitIntervalNeumannSpectrum.eigenvalue n) ≤ -1
    change |A| + 1 ≤ unitIntervalNeumannSpectrum.eigenvalue n at hlambda
    change sigma p uStar vStar
      (unitIntervalNeumannSpectrum.eigenvalue n) ≤
        -unitIntervalNeumannSpectrum.eigenvalue n + |A| at hsigma
    linarith
  rcases finite_nonzero_uniform_gap
      (unitIntervalLinearizedGrowth p uStar vStar) hstable N with
    ⟨finiteRate, hfiniteRate, hfinite⟩
  let rate : ℝ := min finiteRate 1
  have hrate : 0 < rate := lt_min hfiniteRate one_pos
  refine ⟨rate, hrate, hrate, ?_⟩
  intro n hn0
  by_cases hnN : n < N
  · have hmode := hfinite n hnN hn0
    have hrle : rate ≤ finiteRate := min_le_left _ _
    linarith
  · have hmode := htail n (Nat.le_of_not_gt hnN)
    have hrle : rate ≤ 1 := min_le_right _ _
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- In the positive-logistic branch, adding the zero-mode damping `a*alpha`
to the extracted nonzero gap yields a full spectral gap. -/
theorem unitIntervalLinearSpectralGap_of_linearlyStable_of_a_pos
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar)
    (ha : 0 < p.a) :
    ∃ rate > 0, UnitIntervalLinearSpectralGap p uStar vStar rate := by
  rcases unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable with
    ⟨nonzeroRate, hnonzeroRate, hnonzeroGap⟩
  let rate : ℝ := min nonzeroRate (p.a * p.α)
  have hdamp : 0 < p.a * p.α := mul_pos ha p.hα
  have hrate : 0 < rate := lt_min hnonzeroRate hdamp
  refine ⟨rate, hrate, hrate, ?_⟩
  intro n
  by_cases hn0 : n = 0
  · subst n
    have hrle : rate ≤ p.a * p.α := min_le_right _ _
    simpa [unitIntervalLinearizedGrowth, unitIntervalNeumannSpectrum, sigma]
      using (neg_le_neg hrle)
  · have hmode := hnonzeroGap.2 n hn0
    have hrle : rate ≤ nonzeroRate := min_le_left _ _
    linarith
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set
open scoped Topology
namespace Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Closed-boundary upgrade of an interior agreement (density bridge).**  Two
functions that agree on the open interior `(0,1)` and are *continuous on the
closed* `[0,1]` agree on all of `[0,1]`, including the endpoints.  The interior
`(0,1)` is dense in `[0,1]` (its closure is `[0,1]`), so the agreement extends to
the closure by `Set.EqOn.of_subset_closure`.  This converts the open-interior
heat-value representation (`DuhamelHeatValueRepresentation`, stated on `Ioo`) into
the closed-`Icc` agreement that the Neumann IBP / energy machinery consumes,
*provided* closed-`[0,1]` continuity is available (which conjunct (7)'s
`ContDiffOn ℝ 2 _ (Icc 0 1)` supplies). -/
theorem eqOn_Icc_of_eqOn_Ioo_of_continuousOn
    {f S : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hS : ContinuousOn S (Set.Icc (0 : ℝ) 1))
    (h : Set.EqOn f S (Set.Ioo (0 : ℝ) 1)) :
    Set.EqOn f S (Set.Icc (0 : ℝ) 1) := by
  refine Set.EqOn.of_subset_closure h hf hS Set.Ioo_subset_Icc_self ?_
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
end Chemotaxis.IntervalFullKernelRegularity
end

section
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain Chemotaxis.PDE MeasureTheory Filter
open Chemotaxis.IntervalResolverLaplacianTransfer
open Chemotaxis.IntervalCoupledClassicalBallEstimates
open Chemotaxis.IntervalDomainExistence
open scoped Topology
namespace Chemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Zero endpoint derivative of any lift at `x = 0`.**  For every
`g : intervalDomainPoint → ℝ`, the zero-extension `intervalDomainLift g` has
`deriv … 0 = 0`: if it is differentiable at `0` the constant-`0` left side pins
the derivative to `0`; otherwise `deriv` is `0` by convention. -/
theorem intervalDomainLift_deriv_at_zero_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 0
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Iio (0 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.1 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 0 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Iio (0 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Iio (0 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Zero endpoint derivative of any lift at `x = 1`** (right-endpoint mirror of
`intervalDomainLift_deriv_at_zero_eq_zero`). -/
theorem intervalDomainLift_deriv_at_one_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 1
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Ioi (1 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 1 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Ioi (1 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi (1 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Ioi (1 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff
end Chemotaxis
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
open Set Topology
open scoped Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful chemical slice agrees with its Neumann resolver on the closed
unit interval. -/
theorem solution_v_eq_resolver_pointwise_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  let R : ℝ → ℝ := fun z =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
      unitIntervalCosineMode k z
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hRcont : Continuous R := by
    have hsrcL2 : Summable fun k : ℕ =>
        ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
      simpa [Chemotaxis.Paper2.intervalNeumannResolverSourceCoeff_zero] using
        resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
    have hseries0 := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 0
    have habs : Summable fun k : ℕ =>
        |(intervalNeumannResolverCoeff p (u t) k).re| := by
      simpa [unitIntervalCosineMode, Real.norm_eq_abs] using hseries0.norm
    refine continuous_tsum (fun k => ?_) habs (fun k z => ?_)
    · exact continuous_const.mul
        (Real.continuous_cos.comp (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul]
      have hcos : |unitIntervalCosineMode k z| ≤ 1 :=
        Real.abs_cos_le_one _
      exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)).trans_eq
        (mul_one _)
  have hVcont : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hIoo : EqOn R (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hagree := solution_v_eq_resolver_pointwiseM hsol ht hy
    simpa [R, intervalNeumannResolverR] using hagree
  have hIcc : EqOn R (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    Chemotaxis.IntervalFullKernelRegularity.eqOn_Icc_of_eqOn_Ioo_of_continuousOn
      hRcont.continuousOn hVcont hIoo
  simpa [R, intervalNeumannResolverR] using hIcc hx
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerFactor_one_le (p : CM2Params) (uStar : ℝ) :
    1 ≤ paper3FluxExpansionPowerFactor p uStar := by
  exact le_max_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerCeiling_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < paper3FluxExpansionPowerCeiling p uStar := by
  unfold paper3FluxExpansionPowerCeiling
  have hR : 0 ≤ 3 * uStar / 2 := by positivity
  linarith [Real.rpow_nonneg hR p.m]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.HeatKernelGradientEstimates
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma paper3ResolvedSourceValue_series_summable
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    Summable fun k : ℕ =>
      a k * intervalNeumannResolverWeight p k *
        unitIntervalCosineMode k x := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverWeight p k * unitIntervalCosineMode k x
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverWeight_sq_summable p)
    intro k
    have hcos : (unitIntervalCosineMode k x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcos
  have hprod : Summable fun k : ℕ => a k * m k := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((ha.add hm).mul_left (1 / 2))
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a k), sq_abs (m k),
      sq_nonneg (|a k| - |m k|)]
  convert hprod using 1
  funext k
  dsimp [m]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ResolvedSourceValue_add
    (p : CM2Params) {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2)
    (hb : Summable fun k => (b k) ^ 2) (x : ℝ) :
    paper3ResolvedSourceValue p (fun k => a k + b k) x =
      paper3ResolvedSourceValue p a x + paper3ResolvedSourceValue p b x := by
  unfold paper3ResolvedSourceValue
  rw [← (paper3ResolvedSourceValue_series_summable p ha x).tsum_add
    (paper3ResolvedSourceValue_series_summable p hb x)]
  refine tsum_congr (fun k => ?_)
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Real
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact value-series decomposition of the elliptic signal perturbation. -/
theorem paper3IntervalResolver_value_sub_eq_signalComponents
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1)
    (hsource_u : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u k).re) ^ 2)
    (hsource_star : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re) ^ 2)
    (hsource_lin : Summable fun k : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2)
    (hsource_rem : Summable fun k : ℕ =>
      (paper3QuadraticEllipticSourceCoeffReal p uStar u k) ^ 2)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p u x -
        intervalNeumannResolverR p (fun _ => uStar) x =
      paper3LinearSignalValue p uStar u x.1 +
        paper3QuadraticSignalValue p uStar u x.1 := by
  rw [resolverR_apply_eq, resolverR_apply_eq]
  have hsub :=
    (resolver_cosineSeries_summable_of_sourceL2 p hsource_u x.1).tsum_sub
      (resolver_cosineSeries_summable_of_sourceL2 p hsource_star x.1)
  simp only [unitIntervalCosineMode] at hsub
  rw [← hsub]
  simp only [paper3LinearSignalValue, paper3QuadraticSignalValue]
  rw [← paper3ResolvedSourceValue_add p hsource_lin hsource_rem x.1]
  unfold paper3ResolvedSourceValue
  refine tsum_congr (fun k => ?_)
  have hsplit := intervalNeumannResolverCoeff_split
    p uStar u k hlin hrem
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  rw [hre, paper3IntervalEllipticLinearResolvedCoeff_re_eq,
    paper3IntervalEllipticRemainderResolvedCoeff_re_eq]
  simp only [unitIntervalCosineMode]
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann resolver of the constant density `uStar` is the constant
`nu*uStar^gamma/mu`. -/
theorem intervalNeumannResolverR_const
    (p : CM2Params) (uStar : ℝ) (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x =
      p.ν * uStar ^ p.γ / p.μ := by
  rw [resolverR_apply_eq]
  have hterm : ∀ k : ℕ,
      (intervalNeumannResolverCoeff p (fun _ => uStar) k).re *
          Real.cos ((k : ℝ) * Real.pi * x.1) =
        cosineCoeffs (fun _ : ℝ => p.ν * uStar ^ p.γ) k *
          unitIntervalCosineMode k x.1 /
            (p.μ + unitIntervalCosineEigenvalue k) := by
    intro k
    rw [resolverCoeff_re_eq,
      intervalNeumannResolverSourceCoeff_const_re]
    simp only [unitIntervalCosineMode, unitIntervalCosineEigenvalue,
      unitIntervalNeumannSpectrum]
    ring
  rw [tsum_congr hterm]
  exact const_reconstruction p (p.ν * uStar ^ p.γ) x.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The equilibrium elliptic relation identifies the constant resolver with
the prescribed chemical equilibrium. -/
theorem intervalNeumannResolverR_const_eq_vStar
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x = vStar := by
  rw [intervalNeumannResolverR_const]
  rw [div_eq_iff p.hμ.ne']
  simpa [mul_comm] using heq.elliptic_relation.symm
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalSupNorm_le_of_pointwise_abs
    {f : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : intervalDomain.supNorm f ≤ M := by
  have hM0 : 0 ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    exact (abs_nonneg (f x0)).trans (hM x0)
  change intervalDomainSupNorm f ≤ M
  unfold intervalDomainSupNorm
  exact Real.sSup_le (by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hM x) hM0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete `C1` distance of one realized profile is controlled by its strong
coefficient norm. -/
theorem IntervalDomainX2SigmaRealizationBounds.c1Distance_le
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (H : IntervalDomainX2SigmaRealizationBounds sigma uStar w) :
    intervalDomainSectorialC1Distance w (fun _ => uStar) ≤
      (intervalDomainX2SigmaValueTrace sigma +
        intervalDomainX2SigmaDerivativeTrace sigma) *
          intervalDomainX2SigmaDistance sigma uStar w := by
  have hvalue : intervalDomain.supNorm (fun x => w x - uStar) ≤
      intervalDomainX2SigmaValueTrace sigma *
        intervalDomainX2SigmaDistance sigma uStar w :=
    intervalSupNorm_le_of_pointwise_abs H.value_bound
  have hgrad : intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => w y - uStar) x) ≤
      intervalDomainX2SigmaDerivativeTrace sigma *
        intervalDomainX2SigmaDistance sigma uStar w := by
    apply intervalSupNorm_le_of_pointwise_abs
    intro x
    have hnonneg : 0 ≤
        intervalDomain.gradNorm (fun y => w y - uStar) x := by
      change 0 ≤ |deriv (intervalDomainLift (fun y => w y - uStar)) x.1|
      exact abs_nonneg _
    simpa [abs_of_nonneg hnonneg] using H.gradient_bound x
  unfold intervalDomainSectorialC1Distance
  calc
    intervalDomain.supNorm (fun x => w x - uStar) +
        intervalDomain.supNorm
          (fun x => intervalDomain.gradNorm (fun y => w y - uStar) x) ≤
      intervalDomainX2SigmaValueTrace sigma *
          intervalDomainX2SigmaDistance sigma uStar w +
        intervalDomainX2SigmaDerivativeTrace sigma *
          intervalDomainX2SigmaDistance sigma uStar w := add_le_add hvalue hgrad
    _ = _ := by ring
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_source_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  simpa [intervalDomainLift, hx] using
    (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos
    (p : CM2Params) (sigma : ℝ) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
  unfold intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM
  apply lt_min
  · exact intervalDomainX2SigmaLocalNemytskiiRadius_pos huStar
  · apply one_div_pos.mpr
    exact mul_pos
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar))
      (intervalDomainX2SigmaC1Envelope_pos sigma)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    0 < intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
      p sigma uStar vStar heq := by
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hC : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hU : 0 ≤ paper3FluxExpansionPowerCeiling p uStar := by
    exact (paper3FluxExpansionPowerCeiling_pos p heq.u_pos).le
  have hflux : 0 ≤ paper3FluxExpansionL2ConstantGeneralM
      p uStar vStar Csignal := by
    unfold paper3FluxExpansionL2ConstantGeneralM
    dsimp only
    have hCq : 0 ≤ 2 * p.β * Csignal :=
      mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
    have hK0 : 0 ≤
        |paper3SensitivityFactor p.β vStar| * Csignal +
          |paper3SensitivityFactor p.β vStar| * Csignal +
          (2 * p.β * Csignal) * (2 * Csignal) +
          paper3FluxExpansionPowerCeiling p uStar * (2 * p.β * Csignal) *
            (2 * Csignal) := by
      positivity
    positivity
  have hQ : 0 ≤ paper3FluxExpansionFullQuadraticConstantGeneralM
      p uStar vStar Csignal Klog := by
    unfold paper3FluxExpansionFullQuadraticConstantGeneralM
    positivity
  unfold intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
  dsimp only
  exact mul_pos
    (mul_pos (by linarith)
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar)))
    (sq_pos_of_pos (intervalDomainX2SigmaC1Envelope_pos sigma))
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Subtracting a spatial constant does not change the concrete derivative
part of the interval `C¹` gauge, including at the two zero-extension
endpoints. -/
theorem intervalDomain_gradNorm_sub_const_eq
    (f : intervalDomainPoint → ℝ) (c : ℝ) (x : intervalDomainPoint) :
    intervalDomain.gradNorm (fun y => f y - c) x =
      |deriv (intervalDomainLift f) x.1| := by
  change |deriv (intervalDomainLift (fun y => f y - c)) x.1| = _
  by_cases hx0 : x.1 = 0
  · rw [hx0, intervalDomainLift_deriv_at_zero_eq_zero,
      intervalDomainLift_deriv_at_zero_eq_zero]
  by_cases hx1 : x.1 = 1
  · rw [hx1, intervalDomainLift_deriv_at_one_eq_zero,
      intervalDomainLift_deriv_at_one_eq_zero]
  have hx : x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0),
      lt_of_le_of_ne x.2.2 hx1⟩
  have hevent : Filter.EventuallyEq (nhds x.1)
      (intervalDomainLift (fun y => f y - c))
      (fun z => intervalDomainLift f z - c) := by
    refine Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro z hz
    simp [intervalDomainLift, Set.Ioo_subset_Icc_self hz]
  rw [hevent.deriv_eq, deriv_sub_const]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainSupNorm_le_of_pointwise_abs
    {f : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : intervalDomain.supNorm f ≤ M := by
  have hM0 : 0 ≤ M := by
    let x₀ : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    exact (abs_nonneg (f x₀)).trans (hM x₀)
  change intervalDomainSupNorm f ≤ M
  unfold intervalDomainSupNorm
  exact Real.sSup_le (by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hM x) hM0
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_pos
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    0 < intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  unfold intervalDomainStrongBootstrapRadiusGeneralM
  dsimp only
  exact lt_min
    (intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos p sigma heq.u_pos)
    (one_div_pos.mpr (by nlinarith [hA]))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_le_positivity
    (p : CM2Params) (sigma uStar vStar gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomainStrongBootstrapRadiusGeneralM p sigma uStar vStar gap heq ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
  unfold intervalDomainStrongBootstrapRadiusGeneralM
  exact min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_quadratic_small
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq) *
        intervalDomainStrongBootstrapRadiusGeneralM
            p sigma uStar vStar gap heq ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
      intervalDomainStrongBootstrapRadiusGeneralM p sigma uStar vStar gap heq / 4 := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  let r := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  have hr : 0 < r := by
    simpa [r] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap hsigma hsigma1
  have hrDen : r ≤ 1 / (8 * A + 1) := by
    dsimp [r, intervalDomainStrongBootstrapRadiusGeneralM]
    exact min_le_right _ _
  have hden : 0 < 8 * A + 1 := by positivity
  have hmul : (8 * A + 1) * r ≤ 1 := by
    have hraw : r * (8 * A + 1) ≤ 1 :=
      (le_div_iff₀ hden).mp hrDen
    nlinarith
  have hAr : 8 * A * r ≤ 1 := by nlinarith [hr.le]
  have hquad := mul_le_mul_of_nonneg_right hAr hr.le
  change C * K * r ^ 2 * M ≤ r / 4
  dsimp [A] at hquad
  nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Public restarted Stage-A estimate with the radius chosen internally. -/
theorem intervalDomainX2SigmaDistance_restart_exponential_bound_generalM
    {p : CM2Params} {sigma uStar vStar gap a : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (ha : 0 < a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hrestart : intervalDomainX2SigmaDistance sigma uStar (u a) ≤
      intervalDomainStrongBootstrapRadiusGeneralM
        p sigma uStar vStar gap heq / 2) :
    ∀ tau, 0 ≤ tau →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        intervalDomainStrongBootstrapRadiusGeneralM
            p sigma uStar vStar gap heq *
          Real.exp (-(gap / 4) * tau) := by
  apply intervalDomainX2SigmaDistance_restart_exponential_bound_of_small_generalM
    hglobal ha heq hgap hsigmaStrong hsigma1
    (intervalDomainStrongBootstrapRadiusGeneralM_pos p heq hgap.1
      (by linarith) hsigma1)
    (intervalDomainStrongBootstrapRadiusGeneralM_le_positivity
      p sigma uStar vStar gap heq)
    (intervalDomainStrongBootstrapRadiusGeneralM_quadratic_small
      p heq hgap.1 (by linarith) hsigma1)
    hrestart
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The uniform elliptic value/gradient estimates specialized to a realized
faithful general-`m` `X_2^sigma` slice. -/
theorem paper3SignalComponents_strong_bounds_of_X2Sigma_ball_generalM
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar) :
    let C := paper3UniformSignalStrongConstant p uStar heq.u_pos
    let M := intervalDomainX2SigmaC1Envelope sigma *
      intervalDomainX2SigmaDistance sigma uStar (u t)
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2 := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let M := intervalDomainX2SigmaC1Envelope sigma * d
  have hNemRad : d ≤ intervalDomainX2SigmaLocalNemytskiiRadius
      sigma uStar := hsmall.trans (min_le_left _ _)
  have henv := Hreal.local_envelope_bounds hNemRad
  have hM0 : 0 ≤ M := by simpa [M, d] using henv.1
  have hvalue : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ M := by
    simpa [M, d] using henv.2.2.1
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
    exact ⟨by linarith [neg_le_of_abs_le ha], by linarith [le_of_abs_le ha]⟩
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
  rcases paper3SignalSourceRegularity_of_classical_slice_generalM hsol ht heq with
    ⟨⟨Hlin, Hquad⟩⟩
  simpa [M, d] using
    paper3SignalComponents_strong_bounds_uniform
      p heq.u_pos hM0 (u t) hu_near hphi
        Hlin.profile_aestronglyMeasurable
        Hquad.profile_aestronglyMeasurable hphi_sup hphi_l2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the faithful local strong ball, the elliptically resolved signal is
controlled in the concrete `C¹` gauge by the strong population distance. -/
theorem intervalDomainMSignal_c1Distance_le_X2Sigma
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar) :
    intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
      4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
        intervalDomainX2SigmaC1Envelope sigma *
          intervalDomainX2SigmaDistance sigma uStar (u t) := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let E := intervalDomainX2SigmaC1Envelope sigma
  let M := E * d
  let C := paper3UniformSignalStrongConstant p uStar heq.u_pos
  have hNemRad : d ≤ intervalDomainX2SigmaLocalNemytskiiRadius
      sigma uStar := hsmall.trans (min_le_left _ _)
  have henv := Hreal.local_envelope_bounds hNemRad
  have hM0 : 0 ≤ M := by simpa [M, E, d] using henv.1
  have hM1 : M ≤ 1 := by simpa [M, E, d] using henv.2.1
  have hC : 0 < C := by
    simpa [C] using paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hsignal := paper3SignalComponents_strong_bounds_of_X2Sigma_ball_generalM
    hsol ht heq Hreal hsmall
  let Hsplit := intervalSolutionSignalSplitData_of_classical_slice_generalM
    (p := p) (uStar := uStar) hsol ht
  have hvalue : ∀ x : intervalDomainPoint,
      |v t x - vStar| ≤ 2 * C * M := by
    intro x
    have hphys := solution_v_eq_resolver_pointwise_IccM hsol ht x.2
    have hlift : intervalDomainLift (v t) x.1 = v t x :=
      intervalDomainLift_coe_apply (v t) x
    rw [hlift] at hphys
    have hphys' : intervalNeumannResolverR p (u t) x = v t x := by
      simpa using hphys
    have hsplit := paper3IntervalResolver_value_sub_eq_signalComponents
      p uStar (u t) Hsplit.linear_integrable Hsplit.remainder_integrable
      Hsplit.source_sq_summable Hsplit.equilibrium_source_sq_summable
      Hsplit.linear_source_sq_summable Hsplit.remainder_source_sq_summable x
    have hconst := intervalNeumannResolverR_const_eq_vStar p heq x
    have heqValue : v t x - vStar =
        paper3LinearSignalValue p uStar (u t) x.1 +
          paper3QuadraticSignalValue p uStar (u t) x.1 := by
      linarith [hphys']
    rw [heqValue]
    calc
      |paper3LinearSignalValue p uStar (u t) x.1 +
          paper3QuadraticSignalValue p uStar (u t) x.1| ≤
        |paper3LinearSignalValue p uStar (u t) x.1| +
          |paper3QuadraticSignalValue p uStar (u t) x.1| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hsignal x.1 x.2).1
          (hsignal x.1 x.2).2.2.2.1
      _ ≤ 2 * C * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hgrad : ∀ x : intervalDomainPoint,
      intervalDomain.gradNorm (fun y => v t y - vStar) x ≤ 2 * C * M := by
    intro x
    rw [intervalDomain_gradNorm_sub_const_eq]
    have hphys := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht x.2
    rw [resolverGradReal_eq p (u t) x] at hphys
    have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
      p uStar (u t) Hsplit.linear_integrable Hsplit.remainder_integrable
      Hsplit.source_sq_summable Hsplit.equilibrium_source_sq_summable
      Hsplit.linear_source_sq_summable Hsplit.remainder_source_sq_summable x
    have hconst := intervalNeumannResolverRGrad_const p uStar x
    have heqGrad : deriv (intervalDomainLift (v t)) x.1 =
        paper3LinearSignalGradient p uStar (u t) x.1 +
          paper3QuadraticSignalGradient p uStar (u t) x.1 := by
      linarith
    rw [heqGrad]
    calc
      |paper3LinearSignalGradient p uStar (u t) x.1 +
          paper3QuadraticSignalGradient p uStar (u t) x.1| ≤
        |paper3LinearSignalGradient p uStar (u t) x.1| +
          |paper3QuadraticSignalGradient p uStar (u t) x.1| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hsignal x.1 x.2).2.1
          (hsignal x.1 x.2).2.2.2.2.1
      _ ≤ 2 * C * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hvalueSup : intervalDomain.supNorm (fun x => v t x - vStar) ≤
      2 * C * M := intervalDomainSupNorm_le_of_pointwise_abs hvalue
  have hgradSup : intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) ≤
      2 * C * M := by
    apply intervalDomainSupNorm_le_of_pointwise_abs
    intro x
    have hx0 : 0 ≤ intervalDomain.gradNorm (fun y => v t y - vStar) x := by
      change 0 ≤ |deriv (intervalDomainLift (fun y => v t y - vStar)) x.1|
      exact abs_nonneg _
    simpa [abs_of_nonneg hx0] using hgrad x
  unfold intervalDomainSectorialC1Distance
  calc
    intervalDomain.supNorm (fun x => v t x - vStar) +
        intervalDomain.supNorm
          (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) ≤
      2 * C * M + 2 * C * M := add_le_add hvalueSup hgradSup
    _ = 4 * C * E * d := by simp [M]; ring
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params)
    (hentry : IntervalDomainMSupToStrongBasinEntry p) :
    IntervalDomainMWeakSupEventualSpectralSemigroupOrbitBound p := by
  intro uStar vStar ha heq hstable
  rcases unitIntervalLinearSpectralGap_of_linearlyStable_of_a_pos
      p heq hstable ha with ⟨gap, hgap0, hgap⟩
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by norm_num [sigma]
  have hsigma1 : sigma < 1 := by norm_num [sigma]
  rcases hentry sigma uStar vStar gap hsigmaStrong hsigma1 heq hgap with
    ⟨delta, hdelta, t₀, ht₀, henter⟩
  let R : ℝ := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let rate : ℝ := gap / 4
  let Cu : ℝ := intervalDomainX2SigmaValueTrace sigma +
    intervalDomainX2SigmaDerivativeTrace sigma
  let Cv : ℝ := 4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
    intervalDomainX2SigmaC1Envelope sigma
  let C : ℝ := (1 + Cu + Cv) * R * Real.exp (rate * t₀)
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap0 (by norm_num [sigma] : 0 < sigma) hsigma1
  have hrate : 0 < rate := by dsimp [rate]; linarith
  have hCu : 0 ≤ Cu := by
    dsimp [Cu]
    exact add_nonneg (intervalDomainX2SigmaValueTrace_nonneg sigma)
      (intervalDomainX2SigmaDerivativeTrace_nonneg sigma)
  have hCv : 0 ≤ Cv := by
    dsimp [Cv]
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le)
      (intervalDomainX2SigmaC1Envelope_pos sigma).le
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by linarith) hR) (Real.exp_pos _)
  refine ⟨delta, hdelta, C, hC, rate, hrate, t₀, ht₀, ?_⟩
  intro u₀ hu₀ hclose u v hglobal htrace
  rcases henter u₀ hu₀ hclose u v hglobal htrace with
    ⟨_hmemEntry, hdistEntry⟩
  have hdecay := intervalDomainX2SigmaDistance_restart_exponential_bound_generalM
    hglobal ht₀ heq hgap hsigmaStrong hsigma1 hdistEntry
  intro t htt₀
  let tau : ℝ := t - t₀
  have htau : 0 ≤ tau := by dsimp [tau]; linarith
  have htpos : 0 < t := lt_of_lt_of_le ht₀ htt₀
  have htEq : t₀ + tau = t := by dsimp [tau]; ring
  have hdist : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      R * Real.exp (-rate * tau) := by
    simpa [R, rate, htEq] using hdecay tau htau
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  let hsol := hglobal T hT
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨htpos, htT⟩
  have hmem : IntervalDomainX2SigmaPerturbation sigma uStar (u t) :=
    intervalDomainMX2SigmaPerturbation_of_classical_positive
      hsol htmem hsigma1.le
  have hcont : Continuous (u t) := solutionSlice_continuous hsol htmem
  have Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) :=
    intervalDomainX2SigmaRealizationBounds_of_continuous
      hsigmaStrong hcont hmem
  have hexple : Real.exp (-rate * tau) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [hrate.le, htau]
  have hdistR : intervalDomainX2SigmaDistance sigma uStar (u t) ≤ R := by
    calc
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
          R * Real.exp (-rate * tau) := hdist
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hexple hR.le
      _ = R := mul_one R
  have hlocal : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar :=
    hdistR.trans (intervalDomainStrongBootstrapRadiusGeneralM_le_positivity
      p sigma uStar vStar gap heq)
  have huC1 := Hreal.c1Distance_le
  have hvC1 := intervalDomainMSignal_c1Distance_le_X2Sigma
    hsol htmem heq Hreal hlocal
  have hsumC1 :
      intervalDomainSectorialC1Distance (u t) (fun _ => uStar) +
          intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
        (Cu + Cv) * intervalDomainX2SigmaDistance sigma uStar (u t) := by
    calc
      _ ≤ Cu * intervalDomainX2SigmaDistance sigma uStar (u t) +
          Cv * intervalDomainX2SigmaDistance sigma uStar (u t) := by
        exact add_le_add (by simpa [Cu] using huC1)
          (by simpa [Cv] using hvC1)
      _ = _ := by ring
  have hexpShift :
      Real.exp (-rate * tau) =
        Real.exp (rate * t₀) * Real.exp (-rate * t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [tau]
    ring
  calc
    intervalDomainSectorialC1Distance (u t) (fun _ => uStar) +
        intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
      (Cu + Cv) * intervalDomainX2SigmaDistance sigma uStar (u t) := hsumC1
    _ ≤ (Cu + Cv) * (R * Real.exp (-rate * tau)) :=
      mul_le_mul_of_nonneg_left hdist (add_nonneg hCu hCv)
    _ ≤ C * Real.exp (-rate * t) := by
      rw [hexpShift]
      dsimp [C]
      have he0 : 0 ≤ Real.exp (rate * t₀) := (Real.exp_pos _).le
      have het0 : 0 ≤ Real.exp (-rate * t) := (Real.exp_pos _).le
      nlinarith [mul_nonneg hR.le (mul_nonneg he0 het0)]
