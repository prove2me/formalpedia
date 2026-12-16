-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_minimal_argmax_uniform_strict_slope
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:33:33.924452+00:00
-- url     : https://prove2.me/submissions/550b246a-e3f2-4e77-bee7-2164202e3364

import Definitions.hex_17.hex_11.Def_Chemotaxis_Paper2_IntervalDomainLogisticWeakH2Conversion
import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_81.hex_bb.Def_Chemotaxis_Paper2_IntervalTruncatedWeakBarrierComparison
import Definitions.hex_15.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainMMinimalChiNonposConvergence
import Mathlib
import Theorems.hex_49.hex_01.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_left_M_strict
import Theorems.hex_fe.hex_94.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_right_M_strict
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_84.hex_58.Thm_Chemotaxis_Paper3_cosineResolver_ge_massGap_interior

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Second-derivative test at a local minimum.**  If `f` is
differentiable near `x`, its derivative has derivative `D` at `x`, and
`x` is a local minimum of `f`, then `0 ≤ D`. -/
theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {x D : ℝ}
    (hmin : IsLocalMin f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    0 ≤ D := by
  by_contra hD
  push Not at hD
  -- The derivative vanishes at the local minimum.
  have hf'0 : deriv f x = 0 := hmin.deriv_eq_zero
  -- The slope of `deriv f` at `x` tends to `D < 0`; to the right of `x`
  -- this forces `deriv f y < 0`.
  have hslope : Filter.Tendsto (slope (deriv f) x)
      (nhdsWithin x {x}ᶜ) (nhds D) :=
    hasDerivAt_iff_tendsto_slope.mp hf''
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ,
      slope (deriv f) x y < D / 2 :=
    hslope.eventually_lt_const (by linarith)
  have hIoi_sub : Set.Ioi x ⊆ ({x}ᶜ : Set ℝ) := fun y hy =>
    Set.mem_compl_singleton_iff.mpr (ne_of_gt hy)
  have hev' : ∀ᶠ y in nhdsWithin x (Set.Ioi x),
      slope (deriv f) x y < D / 2 :=
    hev.filter_mono (nhdsWithin_mono x hIoi_sub)
  have hneg : ∀ᶠ y in nhdsWithin x (Set.Ioi x), deriv f y < 0 := by
    filter_upwards [hev', self_mem_nhdsWithin] with y hy hyI
    have hyx : 0 < y - x := sub_pos.mpr hyI
    have hslope_eq : slope (deriv f) x y = deriv f y / (y - x) := by
      rw [slope_def_field, hf'0]
      ring
    rw [hslope_eq] at hy
    have hD2 : D / 2 < 0 := by linarith
    have := (div_lt_iff₀ hyx).mp (lt_trans hy hD2)
    linarith [this]
  -- Extract concrete radii from the three eventual facts.
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hboth : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y ∧ f x ≤ f y :=
    hdiff.and hmin
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨ε, hε, hball⟩ := hboth
  set η : ℝ := min ((u - x) / 2) (ε / 2) with hη_def
  have hux : 0 < u - x := sub_pos.mpr hu_mem
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  -- All points of `[x, x+η]` are differentiable and ≥ f x.
  have hIcc_props : ∀ y ∈ Set.Icc x (x + η),
      DifferentiableAt ℝ f y ∧ f x ≤ f y := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : η ≤ ε / 2 := min_le_right _ _
      linarith [hy.1, hy.2]
    · linarith [hy.1, hy.2, hε]
  -- `deriv f < 0` on the open part.
  have hderiv_neg : ∀ y ∈ Set.Ioo x (x + η), deriv f y < 0 := by
    intro y hy
    apply hu_sub
    have : η ≤ (u - x) / 2 := min_le_left _ _
    exact ⟨hy.1, by linarith [hy.2]⟩
  -- Strict decrease on `[x, x+η]` contradicts the local minimum.
  have hcont : ContinuousOn f (Set.Icc x (x + η)) := fun y hy =>
    ((hIcc_props y hy).1.continuousAt).continuousWithinAt
  have hanti : StrictAntiOn f (Set.Icc x (x + η)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro y hy
    rw [interior_Icc] at hy
    exact hderiv_neg y hy
  have hlt : f (x + η) < f x :=
    hanti (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hge : f x ≤ f (x + η) :=
    (hIcc_props (x + η) (Set.right_mem_Icc.mpr (by linarith))).2
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Second-derivative test at a local maximum** (negation of the
minimum version). -/
theorem deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x D : ℝ}
    (hmax : IsLocalMax f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    D ≤ 0 := by
  have hminneg : IsLocalMin (fun y => -f y) x := hmax.neg
  have hdiffneg : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z => -f z) y :=
    hdiff.mono (fun y hy => hy.neg)
  have hf''neg : HasDerivAt (deriv (fun z => -f z)) (-D) x := by
    have heq : deriv (fun z => -f z) = fun y => -deriv f y :=
      funext (fun y => deriv.neg)
    rw [heq]
    exact hf''.neg
  linarith [deriv2_nonneg_of_isLocalMin hminneg hdiffneg hf''neg]
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MinPersistenceAtoms (deriv2_nonpos_of_isLocalMax contDiffOn_two_hasDerivAt_pair)
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The zero-extension lift attains a local maximum (over `ℝ`) at an interior
spatial argmax. -/
theorem intervalDomainLift_isLocalMax_of_argmax
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMax (intervalDomainLift u) x.1 := by
  have hxIcc : x.1 ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hint
  have hlift_x : intervalDomainLift u x.1 = u x := by
    rw [intervalDomainLift, dif_pos hxIcc]
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo.mem_nhds hint, fun y hy => ?_⟩
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  rw [hlift_x, intervalDomainLift, dif_pos hyIcc]
  exact hmax ⟨y, hyIcc⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Vanishing spatial derivative at an interior argmax.** -/
theorem interior_argmax_deriv_zero
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift u) x.1) :
    HasDerivAt (intervalDomainLift u) 0 x.1 := by
  have hlm := intervalDomainLift_isLocalMax_of_argmax hmax hint
  have hz : deriv (intervalDomainLift u) x.1 = 0 := hlm.deriv_eq_zero
  have := hdiff.hasDerivAt
  rwa [hz] at this
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Nonpositive second derivative at an interior argmax.** -/
theorem interior_argmax_deriv2_nonpos
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Ioo (0 : ℝ) 1)) :
    deriv (deriv (intervalDomainLift u)) x.1 ≤ 0 := by
  have hlm := intervalDomainLift_isLocalMax_of_argmax hmax hint
  have hdiff_ev : ∀ᶠ y in nhds x.1, DifferentiableAt ℝ (intervalDomainLift u) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hint] with y hy
    exact (hu_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hf'' := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).2
  exact deriv2_nonpos_of_isLocalMax hlm hdiff_ev hf''
end Chemotaxis.MaxPrincipleAtoms
end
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
open Chemotaxis.IntervalDomainResolverStrictPos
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
 theorem intervalMeasure_one_isProbability :
    IsProbabilityMeasure (intervalMeasure 1) := by
  constructor
  unfold intervalMeasure intervalSet
  simp [Real.volume_Icc]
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalPowerSourceGapConstant_pos
    (p : CM2Params) {uStar d : ℝ}
    (huStar : 0 < uStar) (hd : 0 < d) :
    0 < intervalPowerSourceGapConstant p uStar d := by
  unfold intervalPowerSourceGapConstant
  split_ifs with hγ1
  · have hpowStrict : uStar ^ p.γ < (uStar + d) ^ p.γ :=
      Real.rpow_lt_rpow huStar.le (by linarith) p.hγ
    exact mul_pos p.hν (sub_pos.mpr hpowStrict)
  · have hγge : 1 ≤ p.γ := le_of_not_ge hγ1
    have hbase : 0 < uStar + d := by linarith
    exact mul_pos p.hν
      (mul_pos (Real.rpow_pos_of_pos hbase (p.γ - 1)) hd)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The explicit source-gap constant is a lower bound for the integrated
power deficit. -/
theorem intervalPowerSourceGapConstant_le_integral
    (p : CM2Params) {U : ℝ → ℝ} {uStar M d : ℝ}
    (huStar : 0 < uStar) (hd : 0 < d)
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M)
    (hmass : (∫ y, U y ∂(intervalMeasure 1)) = uStar)
    (hMgap : uStar + d ≤ M) :
    intervalPowerSourceGapConstant p uStar d ≤
      ∫ y, p.ν * (M ^ p.γ - U y ^ p.γ) ∂(intervalMeasure 1) := by
  let : IsProbabilityMeasure (intervalMeasure 1) :=
    intervalMeasure_one_isProbability
  have hM : 0 < M := lt_of_lt_of_le (by linarith) hMgap
  have hUint : Integrable U (intervalMeasure 1) :=
    intervalMeasure_integrable_of_continuous_nonneg_le
      hU_cont hU_nonneg hU_le
  have hUpowInt : Integrable (fun y => U y ^ p.γ) (intervalMeasure 1) :=
    intervalMeasure_rpow_integrable_of_continuous_nonneg_le
      p.γ p.hγ.le hU_cont hU_nonneg hU_le
  have hsourceIntegral :
      (∫ y, p.ν * (M ^ p.γ - U y ^ p.γ) ∂(intervalMeasure 1)) =
        p.ν * (M ^ p.γ - ∫ y, U y ^ p.γ ∂(intervalMeasure 1)) := by
    rw [integral_const_mul]
    have hconst : Integrable (fun _y : ℝ => M ^ p.γ) (intervalMeasure 1) :=
      integrable_const _
    rw [integral_sub hconst hUpowInt,
      intervalMeasure_integral_const (L := (1 : ℝ)) (c := M ^ p.γ) (by norm_num)]
    ring
  by_cases hγ1 : p.γ ≤ 1
  · have hbase : 0 ≤ uStar + d := by linarith
    have hpowStrict : uStar ^ p.γ < (uStar + d) ^ p.γ :=
      Real.rpow_lt_rpow huStar.le (by linarith) p.hγ
    have hJensen :
        (∫ y, U y ^ p.γ ∂(intervalMeasure 1)) ≤ uStar ^ p.γ := by
      have hj := (Real.concaveOn_rpow p.hγ.le hγ1).le_map_integral
        (Real.continuous_rpow_const p.hγ.le).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall hU_nonneg) hUint
        (by (exact hUpowInt))
      simpa [Function.comp_apply, hmass] using hj
    have hMpow : (uStar + d) ^ p.γ ≤ M ^ p.γ :=
      Real.rpow_le_rpow hbase hMgap p.hγ.le
    rw [hsourceIntegral]
    rw [intervalPowerSourceGapConstant, if_pos hγ1]
    exact mul_le_mul_of_nonneg_left (by linarith) p.hν.le
  · have hγge : 1 ≤ p.γ := le_of_not_ge hγ1
    have hγsub : 0 ≤ p.γ - 1 := sub_nonneg.mpr hγge
    have hbase : 0 < uStar + d := by linarith
    have hpoint : ∀ y,
        U y ^ p.γ ≤ M ^ (p.γ - 1) * U y := by
      intro y
      have hUrpow : U y ^ (p.γ - 1) ≤ M ^ (p.γ - 1) :=
        Real.rpow_le_rpow (hU_nonneg y) (hU_le y) hγsub
      calc
        U y ^ p.γ = U y ^ ((p.γ - 1) + 1) := by ring_nf
        _ = U y ^ (p.γ - 1) * U y ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg (hU_nonneg y) hγsub zero_le_one
        _ = U y ^ (p.γ - 1) * U y := by rw [Real.rpow_one]
        _ ≤ M ^ (p.γ - 1) * U y :=
          mul_le_mul_of_nonneg_right hUrpow (hU_nonneg y)
    have hlinearInt : Integrable
        (fun y => M ^ (p.γ - 1) * U y) (intervalMeasure 1) :=
      hUint.const_mul _
    have hpowIntegral :
        (∫ y, U y ^ p.γ ∂(intervalMeasure 1)) ≤
          M ^ (p.γ - 1) * uStar := by
      have hmono := integral_mono hUpowInt hlinearInt hpoint
      simpa [integral_const_mul, hmass] using hmono
    have hMsplit : M ^ p.γ = M ^ (p.γ - 1) * M := by
      calc
        M ^ p.γ = M ^ ((p.γ - 1) + 1) := by ring_nf
        _ = M ^ (p.γ - 1) * M ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg hM.le hγsub zero_le_one
        _ = M ^ (p.γ - 1) * M := by rw [Real.rpow_one]
    have hbasePow : (uStar + d) ^ (p.γ - 1) ≤ M ^ (p.γ - 1) :=
      Real.rpow_le_rpow hbase.le hMgap hγsub
    have hgapNonneg : 0 ≤ M - uStar := by linarith
    have hproduct : (uStar + d) ^ (p.γ - 1) * d ≤
        M ^ (p.γ - 1) * (M - uStar) := by
      exact mul_le_mul hbasePow (by linarith) hd.le
        (Real.rpow_nonneg hM.le _)
    rw [hsourceIntegral]
    rw [intervalPowerSourceGapConstant, if_neg hγ1]
    apply mul_le_mul_of_nonneg_left _ p.hν.le
    rw [hMsplit]
    exact le_trans hproduct (by linarith)
end Chemotaxis.Paper3
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomainResolverStrictPos
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalTruncatedWeakBarrierComparison
open Chemotaxis.IntervalPicardLimitCoeffConv
open Chemotaxis.IntervalDomainLogisticWeakH2Conversion
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Resolving the power-source deficit is exactly the constant resolver minus
the physical resolver. -/
theorem cosinePowerSourceDeficit_resolver_eq_const_sub
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {U : ℝ → ℝ} {M x : ℝ}
    (hU_cont : Continuous U)
    (hU_eq : ∀ y ∈ Icc (0 : ℝ) 1, U y = intervalDomainLift w y)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑' k, cosineCoeffs (fun y => p.ν * (M ^ p.γ - U y ^ p.γ)) k *
        unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k)) =
      p.ν * M ^ p.γ / p.μ -
        intervalNeumannResolverR p w ⟨x, hx⟩ := by
  let source : ℝ → ℝ := fun y => p.ν * U y ^ p.γ
  let constSource : ℝ → ℝ := fun _y => p.ν * M ^ p.γ
  have hsource_cont : Continuous source := by
    dsimp [source]
    exact continuous_const.mul
      ((Real.continuous_rpow_const p.hγ.le).comp hU_cont)
  have hsource_coeff : ∀ k,
      cosineCoeffs source k =
        (intervalNeumannResolverSourceCoeff p w k).re := by
    intro k
    calc
      cosineCoeffs source k =
          cosineCoeffs
            (fun y => p.ν * intervalDomainLift w y ^ p.γ) k := by
              apply cosineCoeffs_congr_on_Icc
              intro y hy
              simp only [source]
              rw [hU_eq y hy]
      _ = (intervalNeumannResolverSourceCoeff p w k).re := by
        symm
        exact resolverSourceCoeff_re_eq_cosineCoeffs p w k
  have hdef_coeff : ∀ k,
      cosineCoeffs (fun y => p.ν * (M ^ p.γ - U y ^ p.γ)) k =
        cosineCoeffs constSource k - cosineCoeffs source k := by
    intro k
    calc
      cosineCoeffs (fun y => p.ν * (M ^ p.γ - U y ^ p.γ)) k =
          cosineCoeffs (fun y => constSource y - source y) k := by
            apply cosineCoeffs_congr_on_Icc
            intro y _hy
            dsimp [constSource, source]
            ring
      _ = cosineCoeffs constSource k - cosineCoeffs source k :=
        cosineCoeffs_sub_eq continuousOn_const hsource_cont.continuousOn k
  have hsource_sq : Summable (fun k : ℕ => (cosineCoeffs source k) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn hsource_cont.continuousOn
  have hconst_sq : Summable
      (fun k : ℕ => (cosineCoeffs constSource k) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn continuousOn_const
  have hsource_sum : Summable (fun k =>
      cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) :=
    summable_resolverTarget (p := p) hsource_sq x
  have hconst_sum : Summable (fun k =>
      cosineCoeffs constSource k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) :=
    summable_resolverTarget (p := p) hconst_sq x
  have hsource_resolver :
      (∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) =
          intervalNeumannResolverR p w ⟨x, hx⟩ := by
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
  have hconst_resolver :
      (∑' k, cosineCoeffs constSource k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) =
          p.ν * M ^ p.γ / p.μ := by
    simpa [constSource] using
      const_reconstruction p (p.ν * M ^ p.γ) x
  calc
    (∑' k, cosineCoeffs (fun y => p.ν * (M ^ p.γ - U y ^ p.γ)) k *
        unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k)) =
        ∑' k, (cosineCoeffs constSource k * unitIntervalCosineMode k x /
            (p.μ + unitIntervalCosineEigenvalue k) -
          cosineCoeffs source k * unitIntervalCosineMode k x /
            (p.μ + unitIntervalCosineEigenvalue k)) := by
              apply tsum_congr
              intro k
              rw [hdef_coeff]
              ring
    _ = (∑' k, cosineCoeffs constSource k * unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k)) -
        ∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k) :=
      hconst_sum.tsum_sub hsource_sum
    _ = p.ν * M ^ p.γ / p.μ -
        intervalNeumannResolverR p w ⟨x, hx⟩ := by
      rw [hconst_resolver, hsource_resolver]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainSignalGapConstant_pos
    (p : CM2Params) {uStar d : ℝ}
    (huStar : 0 < uStar) (hd : 0 < d) :
    0 < intervalDomainSignalGapConstant p uStar d := by
  exact mul_pos (unitIntervalResolverMassGapConstant_pos p)
    (intervalPowerSourceGapConstant_pos p huStar hd)
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.PDE
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis.Paper2.IntervalDomainMChiNonpos
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs intervalNeumannFullKernel
  intervalNeumannFullKernel_integrable)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The quantitative signal gap on `intervalDomainM`. The proof is identical
to `intervalDomain_solution_signalGapConstant_le` but uses
`solution_v_eq_resolver_pointwise_IccM` for the elliptic identification. -/
theorem intervalDomainM_solution_signalGapConstant_le
    (p : CM2Params) {T t uStar M d : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : intervalDomainM.integral (u t) = uStar)
    (hupper : ∀ z : intervalDomainPoint, u t z ≤ M)
    (hMgap : uStar + d ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      intervalDomainSignalGapConstant p uStar d ≤
        p.ν * M ^ p.γ / p.μ - intervalDomainLift (v t) x := by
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
  have hqSource_le := intervalPowerSourceGapConstant_le_integral
    p huStar hd hU_cont hU_nonneg hU_le hU_mass hMgap
  let source : ℝ → ℝ := fun y => p.ν * (M ^ p.γ - U y ^ p.γ)
  have hM : 0 < M := lt_of_lt_of_le (by linarith) hMgap
  have hsource_cont : Continuous source := by
    dsimp [source]
    exact continuous_const.mul
      (continuous_const.sub
        ((Real.continuous_rpow_const p.hγ.le).comp hU_cont))
  have hsource_nonneg : ∀ y, 0 ≤ source y := by
    intro y
    dsimp [source]
    exact mul_nonneg p.hν.le (sub_nonneg.mpr
      (Real.rpow_le_rpow (hU_nonneg y) (hU_le y) p.hγ.le))
  have hsource_upper : ∀ y, source y ≤ p.ν * M ^ p.γ := by
    intro y
    dsimp [source]
    have hpow : 0 ≤ U y ^ p.γ := Real.rpow_nonneg (hU_nonneg y) _
    nlinarith [p.hν.le]
  have hB : 0 ≤ p.ν * M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)
  have hsource_bound : ∀ y, |source y| ≤ p.ν * M ^ p.γ := by
    intro y
    rw [abs_of_nonneg (hsource_nonneg y)]
    exact hsource_upper y
  have hsource_int : Integrable source (intervalMeasure 1) :=
    intervalMeasure_integrable_of_abs_bound
      hsource_cont.aestronglyMeasurable hsource_bound
  intro x hx
  have hresolver := cosineResolver_ge_massGap_Icc p hsource_cont hB
    hsource_nonneg hsource_bound hsource_int hx
  have hmassmul : intervalDomainSignalGapConstant p uStar d ≤
      unitIntervalResolverMassGapConstant p *
      (∫ y, source y ∂(intervalMeasure 1)) := by
    dsimp [intervalDomainSignalGapConstant]
    exact mul_le_mul_of_nonneg_left hqSource_le
      (unitIntervalResolverMassGapConstant_pos p).le
  have halgebra := cosinePowerSourceDeficit_resolver_eq_const_sub
    p hU_cont hU_eq hx (M := M)
  have hv :=
    IntervalDomainM.solution_v_eq_resolver_pointwise_IccM
      hsol ht hx
  calc
    intervalDomainSignalGapConstant p uStar d ≤
        unitIntervalResolverMassGapConstant p *
        (∫ y, source y ∂(intervalMeasure 1)) := hmassmul
    _ ≤ ∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := hresolver
    _ = p.ν * M ^ p.γ / p.μ -
        intervalNeumannResolverR p (u t) ⟨x, hx⟩ := by
          simpa [source] using halgebra
    _ = p.ν * M ^ p.γ / p.μ - intervalDomainLift (v t) x := by
      rw [hv]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At the left boundary, `intervalDomainLift (u t)` is not differentiable
because it equals `u(t,0) > 0` at `x = 0` but vanishes for `x < 0`. -/
 theorem lift_not_differentiableAt_left
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ¬DifferentiableAt ℝ (intervalDomainLift (u t)) 0 := by
  intro hdiff
  have hU0pos : 0 < intervalDomainLift (u t) 0 := by
    rw [intervalDomainLift, dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from
      ⟨le_rfl, zero_le_one⟩)]
    exact hsol.u_pos_prime ht0 htT
  have hzero : ∀ᶠ x in nhdsWithin (0 : ℝ) (Iio 0),
      intervalDomainLift (u t) x = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    rw [intervalDomainLift, dif_neg (fun h : x ∈ Icc (0 : ℝ) 1 =>
      absurd h.1 (not_le.mpr hx))]
  have hleft : Tendsto (intervalDomainLift (u t))
      (nhdsWithin (0 : ℝ) (Iio 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (hzero.mono (fun _ h => h.symm))
  have : (nhdsWithin (0 : ℝ) (Iio 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Iio (a := (0 : ℝ))]; exact le_refl (0 : ℝ))
  linarith [tendsto_nhds_unique hleft
    (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At the right boundary, `intervalDomainLift (u t)` is not differentiable
because it equals `u(t,1) > 0` at `x = 1` but vanishes for `x > 1`. -/
 theorem lift_not_differentiableAt_right
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ¬DifferentiableAt ℝ (intervalDomainLift (u t)) 1 := by
  intro hdiff
  have hU1pos : 0 < intervalDomainLift (u t) 1 := by
    rw [intervalDomainLift, dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
      ⟨zero_le_one, le_rfl⟩)]
    exact hsol.u_pos_prime ht0 htT
  have hzero : ∀ᶠ x in nhdsWithin (1 : ℝ) (Ioi 1),
      intervalDomainLift (u t) x = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    rw [intervalDomainLift, dif_neg (fun h : x ∈ Icc (0 : ℝ) 1 =>
      absurd h.2 (not_le.mpr hx))]
  have hright : Tendsto (intervalDomainLift (u t))
      (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds 0) :=
    tendsto_const_nhds.congr' (hzero.mono (fun _ h => h.symm))
  have : (nhdsWithin (1 : ℝ) (Ioi 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioi (a := (1 : ℝ))]; exact le_refl (1 : ℝ))
  linarith [tendsto_nhds_unique hright
    (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem lift_deriv_zero_at_left
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (intervalDomainLift (u t)) 0 = 0 :=
  deriv_zero_of_not_differentiableAt
    (lift_not_differentiableAt_left hsol ht0 htT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem lift_deriv_zero_at_right
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (intervalDomainLift (u t)) 1 = 0 :=
  deriv_zero_of_not_differentiableAt
    (lift_not_differentiableAt_right hsol ht0 htT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- When `deriv U e = 0`, the physical representative of the chemotaxis
divergence is bounded above by the negative of the signal-gap product.
This quantitative version of `physicalRep_nonpos_at_neumann_argmax`
retains the signal gap instead of just proving `≤ 0`. -/
 theorem physRep_le_neg_signal_of_deriv_zero
    {p : CM2Params} {T t : ℝ} {e q : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (he : e ∈ Icc (0 : ℝ) 1)
    (hdu : deriv (intervalDomainLift (u t)) e = 0)
    (hq : 0 < q)
    (hsignal : q ≤ p.ν * intervalDomainLift (u t) e ^ p.γ / p.μ -
        intervalDomainLift (v t) e) :
    classicalChemDivMPhysicalRep p u v t e ≤
      -(intervalDomainLift (u t) e ^ p.m *
        (1 + intervalDomainLift (v t) e) ^ (-p.β) *
        (p.μ * q)) := by
  have _ := hq
  have hUe_nonneg : 0 ≤ intervalDomainLift (u t) e := by
    simp only [intervalDomainLift, dif_pos he]
    exact (hsol.u_pos_prime ht0 htT).le
  have hVnn : 0 ≤ intervalDomainLift (v t) e := by
    simp only [intervalDomainLift, dif_pos he]
    exact hsol.v_nonneg ht0 htT
  have hbase : 0 < 1 + intervalDomainLift (v t) e := by linarith
  have hrep : classicalChemDivMPhysicalRep p u v t e =
      intervalDomainLift (u t) e ^ p.m *
        (-p.β * (1 + intervalDomainLift (v t) e) ^ (-p.β - 1) *
            deriv (intervalDomainLift (v t)) e ^ 2 +
          (1 + intervalDomainLift (v t) e) ^ (-p.β) *
            (p.μ * intervalDomainLift (v t) e -
              p.ν * intervalDomainLift (u t) e ^ p.γ)) := by
    simp only [classicalChemDivMPhysicalRep]
    rw [hdu]
    ring
  have hA : -p.β * (1 + intervalDomainLift (v t) e) ^ (-p.β - 1) *
      deriv (intervalDomainLift (v t)) e ^ 2 ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · apply mul_nonpos_of_nonpos_of_nonneg
      · exact neg_nonpos.mpr p.hβ
      · exact Real.rpow_nonneg hbase.le _
    · exact sq_nonneg _
  have hsignal_neg : p.μ * intervalDomainLift (v t) e -
      p.ν * intervalDomainLift (u t) e ^ p.γ ≤ -(p.μ * q) := by
    have h1 : p.μ * q ≤ p.ν * intervalDomainLift (u t) e ^ p.γ -
        p.μ * intervalDomainLift (v t) e := by
      have := mul_le_mul_of_nonneg_left hsignal p.hμ.le
      rw [mul_sub, mul_div_cancel₀ _ p.hμ.ne'] at this
      exact this
    linarith
  have hbase_rpow : 0 < (1 + intervalDomainLift (v t) e) ^ (-p.β) :=
    Real.rpow_pos_of_pos hbase _
  have hB : (1 + intervalDomainLift (v t) e) ^ (-p.β) *
      (p.μ * intervalDomainLift (v t) e -
        p.ν * intervalDomainLift (u t) e ^ p.γ) ≤
      (1 + intervalDomainLift (v t) e) ^ (-p.β) * (-(p.μ * q)) :=
    mul_le_mul_of_nonneg_left hsignal_neg hbase_rpow.le
  have hsum : -p.β * (1 + intervalDomainLift (v t) e) ^ (-p.β - 1) *
      deriv (intervalDomainLift (v t)) e ^ 2 +
    (1 + intervalDomainLift (v t) e) ^ (-p.β) *
      (p.μ * intervalDomainLift (v t) e -
        p.ν * intervalDomainLift (u t) e ^ p.γ) ≤
    (1 + intervalDomainLift (v t) e) ^ (-p.β) * (-(p.μ * q)) := by
    linarith [hA, hB]
  rw [hrep]
  have := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hUe_nonneg p.m)
  calc intervalDomainLift (u t) e ^ p.m *
      (-p.β * (1 + intervalDomainLift (v t) e) ^ (-p.β - 1) *
          deriv (intervalDomainLift (v t)) e ^ 2 +
        (1 + intervalDomainLift (v t) e) ^ (-p.β) *
          (p.μ * intervalDomainLift (v t) e -
            p.ν * intervalDomainLift (u t) e ^ p.γ))
    ≤ intervalDomainLift (u t) e ^ p.m *
      ((1 + intervalDomainLift (v t) e) ^ (-p.β) * (-(p.μ * q))) := this
    _ = -(intervalDomainLift (u t) e ^ p.m *
      (1 + intervalDomainLift (v t) e) ^ (-p.β) * (p.μ * q)) := by ring
end
end Chemotaxis.Paper3
end

open Chemotaxis.PDE
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis.Paper2.IntervalDomainMChiNonpos
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs intervalNeumannFullKernel
  intervalNeumannFullKernel_integrable)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T t uStar d B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ < 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : intervalDomainM.integral (u t) = uStar)
    (hmax : ∀ y, u t y ≤ u t x)
    (hMgap : uStar + d ≤ intervalDomainLift (u t) x.1)
    (hMB : intervalDomainLift (u t) x.1 ≤ B) :
    intervalDomain.timeDeriv u t x ≤
      -intervalDomainMMinimalMaxDissipationConstant p uStar d B := by
  let M : ℝ := intervalDomainLift (u t) x.1
  have hliftx : intervalDomainLift (u t) x.1 = u t x := by
    simp only [intervalDomainLift]
    exact (dif_pos x.2).trans
      (congrArg (u t) (Subtype.coe_eta x x.2))
  have hupper : ∀ z : intervalDomainPoint, u t z ≤ M := by
    intro z
    dsimp [M]
    rw [hliftx]
    exact hmax z
  have hsignalAll := intervalDomainM_solution_signalGapConstant_le
    p hsol ⟨ht0, htT⟩ huStar hd hmass hupper hMgap
  have hsignal := hsignalAll x.1 x.2
  have hqpos := intervalDomainSignalGapConstant_pos p huStar hd
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith) hMgap
  have hBnonneg : 0 ≤ B := le_trans hMpos.le hMB
  have hMpow : M ^ p.γ ≤ B ^ p.γ :=
    Real.rpow_le_rpow hMpos.le hMB p.hγ.le
  have hvliftx : intervalDomainLift (v t) x.1 = v t x := by
    simp only [intervalDomainLift]
    exact (dif_pos x.2).trans
      (congrArg (v t) (Subtype.coe_eta x x.2))
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x.1 := by
    rw [hvliftx]
    exact hsol.v_nonneg ht0 htT
  have hv_upper : intervalDomainLift (v t) x.1 ≤
      p.ν * B ^ p.γ / p.μ := by
    have hsignal0 : 0 ≤ p.ν * M ^ p.γ / p.μ -
        intervalDomainLift (v t) x.1 := le_trans hqpos.le hsignal
    have hmul : p.ν * M ^ p.γ ≤ p.ν * B ^ p.γ :=
      mul_le_mul_of_nonneg_left hMpow p.hν.le
    have hdiv : p.ν * M ^ p.γ / p.μ ≤
        p.ν * B ^ p.γ / p.μ :=
      div_le_div_of_nonneg_right hmul p.hμ.le
    linarith
  have hbaseV : 0 < 1 + intervalDomainLift (v t) x.1 := by linarith
  have hbase_le : 1 + intervalDomainLift (v t) x.1 ≤
      1 + p.ν * B ^ p.γ / p.μ := by linarith
  have hrpow :
      (1 + p.ν * B ^ p.γ / p.μ) ^ (-p.β) ≤
        (1 + intervalDomainLift (v t) x.1) ^ (-p.β) :=
    Real.rpow_le_rpow_of_nonpos hbaseV hbase_le (neg_nonpos.mpr p.hβ)
  have hMm_pow : (uStar + d) ^ p.m ≤ M ^ p.m :=
    Real.rpow_le_rpow (by linarith) hMgap p.hm.le
  have hfactor :
      (uStar + d) ^ p.m * (1 + p.ν * B ^ p.γ / p.μ) ^ (-p.β) ≤
        M ^ p.m * (1 + intervalDomainLift (v t) x.1) ^ (-p.β) := by
    exact mul_le_mul hMm_pow hrpow
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hbaseV hbase_le) _).le
      (Real.rpow_nonneg hMpos.le _)
  have hμq : 0 ≤ p.μ * intervalDomainSignalGapConstant p uStar d :=
    (mul_pos p.hμ hqpos).le
  have hactual :
      (uStar + d) ^ p.m * (1 + p.ν * B ^ p.γ / p.μ) ^ (-p.β) *
          (p.μ * intervalDomainSignalGapConstant p uStar d) ≤
        M ^ p.m * (1 + intervalDomainLift (v t) x.1) ^ (-p.β) *
          (p.μ * intervalDomainSignalGapConstant p uStar d) :=
    mul_le_mul_of_nonneg_right hfactor hμq
  -- deriv U x = 0 at argmax (interior or boundary)
  have hdu : deriv (intervalDomainLift (u t)) x.1 = 0 := by
    rcases lt_or_eq_of_le x.2.1 with h0 | h0
    · rcases lt_or_eq_of_le x.2.2 with h1 | h1
      · exact (interior_argmax_deriv_zero hmax ⟨h0, h1⟩
          ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo
            ((hsol.regularity.1 t ⟨ht0, htT⟩).1) ⟨h0, h1⟩).1.differentiableAt)).deriv
      · rw [h1]; exact lift_deriv_zero_at_right hsol ht0 htT
    · rw [← h0]; exact lift_deriv_zero_at_left hsol ht0 htT
  -- physRep ≤ -(M^m * (1+V)^(-β) * μq)
  have hphysRep := physRep_le_neg_signal_of_deriv_zero
    hsol ht0 htT x.2 hdu hqpos hsignal
  -- Three-way dispatch: timeDeriv ≤ R - χ₀ * physRep
  have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
      intervalDomainLift (u t) x.1 := by
    intro y
    rw [hliftx]
    unfold intervalDomainLift
    split_ifs with hy
    · exact hmax ⟨y, hy⟩
    · exact (hsol.u_pos_prime ht0 htT).le
  have hstrict : intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
        (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) -
      p.χ₀ * classicalChemDivMPhysicalRep p u v t x.1 := by
    rcases lt_or_eq_of_le x.2.1 with h0 | h0
    · rcases lt_or_eq_of_le x.2.2 with h1 | h1
      · -- interior
        have htmem : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
        obtain ⟨hC2, _, _, _, _, _, _⟩ := hsol.regularity
        have hu_c2 := (hC2 t htmem).1
        have huxx := interior_argmax_deriv2_nonpos hmax ⟨h0, h1⟩ hu_c2
        have hcd_eq : intervalDomainChemotaxisDivM p (u t) (v t) x =
            classicalChemDivMPhysicalRep p u v t x.1 :=
          intervalDomainMChemotaxisDiv_eq_physicalRep_interior
            hsol ht0 htT ⟨h0, h1⟩
        have hpde' : intervalDomain.timeDeriv u t x =
            deriv (deriv (intervalDomainLift (u t))) x.1 -
              p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
                intervalDomainLift (u t) x.1 *
                  (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
          rw [hliftx]
          exact hsol.pde_u ht0 htT
            (show x ∈ intervalDomainM.inside from by
              change x.1 ∈ Ioo (0 : ℝ) 1; exact ⟨h0, h1⟩)
        rw [hcd_eq] at hpde'
        linarith [hpde', huxx]
      · -- right boundary
        have hx11 : x.1 = 1 := h1
        have htd : intervalDomain.timeDeriv u t x =
            deriv (fun r => intervalDomainLift (u r) 1) t := by
          change deriv (fun s => u s x) t =
            deriv (fun r => intervalDomainLift (u r) 1) t
          congr 1; funext r
          rw [intervalDomainLift, dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
            ⟨zero_le_one, le_rfl⟩)]
          exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
        have hmaxlift1 : ∀ y, intervalDomainLift (u t) y ≤
            intervalDomainLift (u t) 1 := by
          intro y; rw [← hx11]; exact hmaxlift y
        have hb := boundary_max_point_right_M_strict hχ.le hsol ht0 htT hmaxlift1
        rw [htd, hx11]
        exact hb
    · -- left boundary
      have hx10 : x.1 = 0 := h0.symm
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 0) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 0) t
        congr 1; funext r
        rw [intervalDomainLift, dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from
          ⟨le_rfl, zero_le_one⟩)]
        exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
      have hmaxlift0 : ∀ y, intervalDomainLift (u t) y ≤
          intervalDomainLift (u t) 0 := by
        intro y; rw [← hx10]; exact hmaxlift y
      have hb := boundary_max_point_left_M_strict hχ.le hsol ht0 htT hmaxlift0
      rw [htd, hx10]
      exact hb
  -- Combine: timeDeriv ≤ R - χ₀ * physRep ≤ R + χ₀ * K
  rw [ha, hb] at hstrict
  simp only [zero_mul, sub_zero, mul_zero] at hstrict
  -- hstrict : timeDeriv ≤ -χ₀ * physRep
  -- hphysRep : physRep ≤ -(M^m * (1+V)^(-β) * μq)
  -- Need: -χ₀ * physRep ≤ χ₀ * (M^m * (1+V)^(-β) * μq)
  have hnχ : 0 ≤ -p.χ₀ := neg_nonneg.mpr hχ.le
  have hbound : -p.χ₀ * classicalChemDivMPhysicalRep p u v t x.1 ≤
      -p.χ₀ * (-(M ^ p.m *
        (1 + intervalDomainLift (v t) x.1) ^ (-p.β) *
        (p.μ * intervalDomainSignalGapConstant p uStar d))) :=
    mul_le_mul_of_nonneg_left hphysRep hnχ
  have hχmul := mul_le_mul_of_nonpos_left hactual hχ.le
  unfold intervalDomainMMinimalMaxDissipationConstant
  nlinarith
