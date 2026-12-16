-- Prove2me | solution 1 for Chemotaxis.SlowChemotaxis.signal_lower_of_mass_upper
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:33:46.345421+00:00
-- url     : https://prove2.me/submissions/eb4e372f-0f7d-4009-beba-848cd5e3888f

import Definitions.hex_17.hex_11.Def_Chemotaxis_Paper2_IntervalDomainLogisticWeakH2Conversion
import Definitions.hex_81.hex_bb.Def_Chemotaxis_Paper2_IntervalTruncatedWeakBarrierComparison
import Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
import Mathlib
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_84.hex_58.Thm_Chemotaxis_Paper3_cosineResolver_ge_massGap_interior

set_option maxSynthPendingDepth 3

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
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalSemigroupComposition
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalTruncatedWeakBarrierComparison
open Chemotaxis.PDE (intervalNeumannResolverWeight)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The resolved cosine series is continuous in space.  The summable majorant
is exactly the existing `ℓ²` source / `ℓ²` resolvent-weight estimate. -/
theorem cosineResolver_continuous (p : CM2Params) {f : ℝ → ℝ}
    (hfsq : Summable (fun k : ℕ => (cosineCoeffs f k) ^ 2)) :
    Continuous (fun x => ∑' k, cosineCoeffs f k * unitIntervalCosineMode k x /
      (p.μ + unitIntervalCosineEigenvalue k)) := by
  have hmajor := summable_abs_sourceCoeff_mul_weight (p := p) hfsq
  refine continuous_tsum (fun k => ?_) hmajor (fun k x => ?_)
  · unfold unitIntervalCosineMode
    fun_prop
  · have hdpos : 0 < p.μ + unitIntervalCosineEigenvalue k := by
      have hlam : 0 ≤ unitIntervalCosineEigenvalue k := by
        unfold unitIntervalCosineEigenvalue
        positivity
      linarith [p.hμ]
    have heig : intervalNeumannResolverWeight p k =
        1 / (p.μ + unitIntervalCosineEigenvalue k) := by
      rw [intervalNeumannResolverWeight]
      congr 2
      rw [show unitIntervalNeumannSpectrum.eigenvalue k =
        (k : ℝ) ^ 2 * Real.pi ^ 2 from rfl, unitIntervalCosineEigenvalue]
      ring
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hdpos, heig,
      div_eq_mul_inv, one_div]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hdpos.le)
    calc
      |cosineCoeffs f k| * |unitIntervalCosineMode k x|
          ≤ |cosineCoeffs f k| * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [unitIntervalCosineMode]
            exact Real.abs_cos_le_one _
      _ = |cosineCoeffs f k| := mul_one _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-interval quantitative mass-to-resolver bound.  Endpoint values are
obtained from the interior theorem by continuity; no boundary maximum
principle or compactness package is assumed. -/
theorem cosineResolver_ge_massGap_Icc
    (p : CM2Params) {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : Continuous f) (hB : 0 ≤ B)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_bound : ∀ y, |f y| ≤ B)
    (hf_int : Integrable f (intervalMeasure 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitIntervalResolverMassGapConstant p * (∫ y, f y ∂(intervalMeasure 1)) ≤
      ∑' k, cosineCoeffs f k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := by
  let Rf : ℝ → ℝ := fun z => ∑' k,
    cosineCoeffs f k * unitIntervalCosineMode k z /
      (p.μ + unitIntervalCosineEigenvalue k)
  have hfsq : Summable (fun n : ℕ => (cosineCoeffs f n) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn hf_cont.continuousOn
  have hRf_cont : Continuous Rf := by
    simpa [Rf] using cosineResolver_continuous p hfsq
  have hsub : Ioo (0 : ℝ) 1 ⊆
      {z : ℝ | unitIntervalResolverMassGapConstant p *
        (∫ y, f y ∂(intervalMeasure 1)) ≤ Rf z} := by
    intro z hz
    simpa [Rf] using cosineResolver_ge_massGap_interior p hf_cont hB hf_nonneg
      hf_bound hf_int hz
  have hclosed : Icc (0 : ℝ) 1 ⊆
      {z : ℝ | unitIntervalResolverMassGapConstant p *
        (∫ y, f y ∂(intervalMeasure 1)) ≤ Rf z} := by
    rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact (isClosed_le continuous_const hRf_cont).closure_subset_iff.mpr hsub
  exact hclosed hx
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A globally continuous nonnegative profile bounded by `M` is integrable
against the unit-interval measure. -/
theorem intervalMeasure_integrable_of_continuous_nonneg_le
    {U : ℝ → ℝ} {M : ℝ}
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M) :
    Integrable U (intervalMeasure 1) := by
  apply intervalMeasure_integrable_of_abs_bound hU_cont.aestronglyMeasurable
  · intro y
    rw [abs_of_nonneg (hU_nonneg y)]
    exact hU_le y
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The power of a bounded nonnegative continuous profile is integrable. -/
theorem intervalMeasure_rpow_integrable_of_continuous_nonneg_le
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    {U : ℝ → ℝ} {M : ℝ}
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M) :
    Integrable (fun y => U y ^ gamma) (intervalMeasure 1) := by
  have hM : 0 ≤ M := le_trans (hU_nonneg 0) (hU_le 0)
  apply intervalMeasure_integrable_of_abs_bound (M := M ^ gamma)
    ((Real.continuous_rpow_const hgamma).comp hU_cont).aestronglyMeasurable
  intro y
  change |U y ^ gamma| ≤ M ^ gamma
  rw [abs_of_nonneg (Real.rpow_nonneg (hU_nonneg y) _)]
  exact Real.rpow_le_rpow (hU_nonneg y) (hU_le y) hgamma
end Chemotaxis.Paper3
end
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomainLogisticWeakH2Conversion
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalMeasure_one_isProbability_signalFloor :
    IsProbabilityMeasure (intervalMeasure 1) := by
  constructor
  unfold intervalMeasure intervalSet
  simp [Real.volume_Icc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A nonnegative profile of mass `uStar` and height at most `M` has the
uniform power-mass lower bound used in Lemma 3.5. -/
theorem intervalMinimalPowerMassLower_le_integral
    (p : CM2Params) {U : ℝ → ℝ} {uStar M : ℝ}
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M)
    (hmass : (∫ y, U y ∂(intervalMeasure 1)) = uStar) :
    intervalMinimalPowerMassLower p uStar M ≤
      ∫ y, U y ^ p.γ ∂(intervalMeasure 1) := by
  let : IsProbabilityMeasure (intervalMeasure 1) :=
    intervalMeasure_one_isProbability_signalFloor
  have hUint : Integrable U (intervalMeasure 1) :=
    intervalMeasure_integrable_of_continuous_nonneg_le
      hU_cont hU_nonneg hU_le
  have hUpowInt : Integrable (fun y => U y ^ p.γ) (intervalMeasure 1) :=
    intervalMeasure_rpow_integrable_of_continuous_nonneg_le
      p.γ p.hγ.le hU_cont hU_nonneg hU_le
  by_cases hγ1 : p.γ ≤ 1
  · have hexp : p.γ - 1 ≤ 0 := sub_nonpos.mpr hγ1
    have hpoint : ∀ y, M ^ (p.γ - 1) * U y ≤ U y ^ p.γ := by
      intro y
      by_cases hUy : U y = 0
      · simp only [hUy, mul_zero]
        exact Real.rpow_nonneg (show (0 : ℝ) ≤ 0 by norm_num) _
      · have hUpos : 0 < U y := lt_of_le_of_ne (hU_nonneg y) (Ne.symm hUy)
        have hpow : M ^ (p.γ - 1) ≤ U y ^ (p.γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hUpos (hU_le y) hexp
        have hadd := Real.rpow_add hUpos (p.γ - 1) 1
        rw [Real.rpow_one] at hadd
        calc
          M ^ (p.γ - 1) * U y ≤ U y ^ (p.γ - 1) * U y :=
            mul_le_mul_of_nonneg_right hpow hUpos.le
          _ = U y ^ ((p.γ - 1) + 1) := hadd.symm
          _ = U y ^ p.γ := by ring_nf
    have hlinearInt : Integrable
        (fun y => M ^ (p.γ - 1) * U y) (intervalMeasure 1) :=
      hUint.const_mul _
    have hmono := integral_mono hlinearInt hUpowInt hpoint
    rw [integral_const_mul, hmass] at hmono
    simpa [intervalMinimalPowerMassLower, hγ1, mul_comm] using hmono
  · have hγge : 1 ≤ p.γ := le_of_not_ge hγ1
    have hj := (convexOn_rpow hγge).map_integral_le
      (Real.continuous_rpow_const p.hγ.le).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hU_nonneg) hUint
      (by (exact hUpowInt))
    simpa [intervalMinimalPowerMassLower, hγ1, Function.comp_apply, hmass]
      using hj
end
end Chemotaxis.Paper3
end

open Filter MeasureTheory Set Topology
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomainLogisticWeakH2Conversion
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {T t uStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hM : 0 < M)
    (hmass : intervalDomainM.integral (u t) = uStar)
    (hupper : ∀ z : intervalDomainPoint, u t z ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p uStar M ≤ intervalDomainLift (v t) x := by
  let U : ℝ → ℝ := liftRepr (u t)
  have hU_cont : Continuous U := by
    apply liftRepr_continuous
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  have hU_eq : ∀ y ∈ Icc (0 : ℝ) 1,
      U y = intervalDomainLift (u t) y := by
    intro y hy
    exact liftRepr_eq_on_Icc hy
  have hU_nonneg : ∀ y, 0 ≤ U y := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact (hsol.u_pos_prime ht.1 ht.2).le
  have hU_le : ∀ y, U y ≤ M := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact hupper _
  have hU_mass : (∫ y, U y ∂(intervalMeasure 1)) = uStar := by
    rw [IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    calc
      (∫ y in (0 : ℝ)..1, U y) =
          ∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y := by
            apply intervalIntegral.integral_congr
            intro y hy
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
            exact hU_eq y hy
      _ = intervalDomainM.integral (u t) := rfl
      _ = uStar := hmass
  have hmoment := intervalMinimalPowerMassLower_le_integral
    p hU_cont hU_nonneg hU_le hU_mass
  let source : ℝ → ℝ := fun y => p.ν * U y ^ p.γ
  have hsource_cont : Continuous source := by
    dsimp [source]
    exact continuous_const.mul
      ((Real.continuous_rpow_const p.hγ.le).comp hU_cont)
  have hsource_nonneg : ∀ y, 0 ≤ source y := by
    intro y
    exact mul_nonneg p.hν.le (Real.rpow_nonneg (hU_nonneg y) _)
  have hsource_upper : ∀ y, source y ≤ p.ν * M ^ p.γ := by
    intro y
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hU_nonneg y) (hU_le y) p.hγ.le) p.hν.le
  have hB : 0 ≤ p.ν * M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)
  have hsource_bound : ∀ y, |source y| ≤ p.ν * M ^ p.γ := by
    intro y
    rw [abs_of_nonneg (hsource_nonneg y)]
    exact hsource_upper y
  have hsource_int : Integrable source (intervalMeasure 1) :=
    intervalMeasure_integrable_of_abs_bound
      hsource_cont.aestronglyMeasurable hsource_bound
  have hsourceMass : p.ν * intervalMinimalPowerMassLower p uStar M ≤
      ∫ y, source y ∂(intervalMeasure 1) := by
    have hsourceIntegral : (∫ y, source y ∂(intervalMeasure 1)) =
        p.ν * ∫ y, U y ^ p.γ ∂(intervalMeasure 1) := by
      dsimp [source]
      rw [integral_const_mul]
    rw [hsourceIntegral]
    exact mul_le_mul_of_nonneg_left hmoment p.hν.le
  intro x hx
  have hresolver := cosineResolver_ge_massGap_Icc p hsource_cont hB
    hsource_nonneg hsource_bound hsource_int hx
  have hmassmul : intervalMinimalSignalLower p uStar M ≤
      unitIntervalResolverMassGapConstant p *
        (∫ y, source y ∂(intervalMeasure 1)) := by
    dsimp [intervalMinimalSignalLower]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hsourceMass
        (unitIntervalResolverMassGapConstant_pos p).le)
  have hsource_coeff : ∀ k,
      cosineCoeffs source k =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    calc
      cosineCoeffs source k =
          cosineCoeffs
            (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
              apply cosineCoeffs_congr_on_Icc
              intro y hy
              dsimp [source]
              rw [hU_eq y hy]
      _ = (intervalNeumannResolverSourceCoeff p (u t) k).re := by
        symm
        exact resolverSourceCoeff_re_eq_cosineCoeffs p (u t) k
  have hsource_resolver :
      (∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) =
          intervalNeumannResolverR p (u t) ⟨x, hx⟩ := by
    unfold intervalNeumannResolverR
    apply tsum_congr
    intro k
    rw [hsource_coeff k, resolverCoeff_re_eq]
    have heig : unitIntervalNeumannSpectrum.eigenvalue k =
        unitIntervalCosineEigenvalue k := by
      rw [show unitIntervalNeumannSpectrum.eigenvalue k =
        (k : ℝ) ^ 2 * Real.pi ^ 2 from rfl, unitIntervalCosineEigenvalue]
      ring
    rw [heig]
    ring
  have hv :=
    Chemotaxis.Paper2.IntervalDomainM.solution_v_eq_resolver_pointwise_IccM hsol ht hx
  calc
    intervalMinimalSignalLower p uStar M ≤
        unitIntervalResolverMassGapConstant p *
          (∫ y, source y ∂(intervalMeasure 1)) := hmassmul
    _ ≤ ∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := hresolver
    _ = intervalNeumannResolverR p (u t) ⟨x, hx⟩ := hsource_resolver
    _ = intervalDomainLift (v t) x := hv
