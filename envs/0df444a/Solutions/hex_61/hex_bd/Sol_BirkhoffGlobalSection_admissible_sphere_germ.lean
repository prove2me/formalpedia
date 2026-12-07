-- Prove2me | solution 1 for BirkhoffGlobalSection.admissible_sphere_germ
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-07T07:17:14.42742+00:00
-- url     : https://prove2.me/submissions/975c642a-bbf4-43bb-96ca-76ff784047b5

import Definitions.hex_e9.hex_65.Def_BirkhoffGlobalSection_EllipticRationalDisk
import Definitions.hex_b4.hex_85.Def_BirkhoffGlobalSection_SphereContact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval
import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere

namespace BirkhoffGlobalSection

section
-- from Scratch/FL1.lean

/-!
# Blueprint Lemma 2.0, part 1: global Picard existence for Lipschitz fields

For a jointly continuous time-dependent vector field `X` on a Banach space that is globally
Lipschitz in space (uniformly in time), the Picard series converges locally uniformly on `ℝ`
and its sum is a global solution of `y' = X t y`.
-/

open MeasureTheory intervalIntegral Set Filter Topology
open scoped Interval NNReal

namespace GlobalFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Picard iterates. -/
def pic (X : ℝ → E → E) (y₀ : E) : ℕ → ℝ → E
  | 0 => fun _ => y₀
  | n + 1 => fun t => y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s)

variable {X : ℝ → E → E}

lemma pic_continuous (hX : Continuous fun p : ℝ × E => X p.1 p.2) (y₀ : E) (n : ℕ) :
    Continuous (pic X y₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous fun s => X s (pic X y₀ n s) :=
      hX.comp (continuous_id.prodMk ih)
    exact continuous_const.add (continuous_iff_continuousAt.2 fun t =>
      ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).continuousAt)

/-- Factorial bound on consecutive Picard differences. -/
lemma pic_diff_bound (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) {T M : ℝ} (hM : ∀ s, |s| ≤ T → ‖X s y₀‖ ≤ M)
    (n : ℕ) : ∀ t, |t| ≤ T →
      ‖pic X y₀ (n + 1) t - pic X y₀ n t‖ ≤ M * L ^ n * |t| ^ (n + 1) / (n + 1).factorial := by
  have hM0 : ∀ s, |s| ≤ T → 0 ≤ M := fun s hs => (norm_nonneg _).trans (hM s hs)
  induction n with
  | zero =>
    intro t ht
    simp only [pic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => X s y₀) (C := M) (fun s hs => by
        apply hM s
        rw [Set.mem_uIoc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t], h2.trans (le_abs_self t) |>.trans ht⟩
        · exact abs_le.2 ⟨by linarith [neg_abs_le t, ht], by linarith [abs_nonneg t, ht]⟩)
    simpa [abs_sub_comm] using this
  | succ n ih =>
    intro t ht
    have hc : ∀ m, Continuous fun s => X s (pic X y₀ m s) := fun m =>
      hX.comp (continuous_id.prodMk (pic_continuous hX y₀ m))
    have heq : pic X y₀ (n + 2) t - pic X y₀ (n + 1) t =
        ∫ s in (0:ℝ)..t, (X s (pic X y₀ (n + 1) s) - X s (pic X y₀ n s)) := by
      rw [show pic X y₀ (n + 2) t = y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ (n + 1) s) from rfl,
        show pic X y₀ (n + 1) t = y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s) from rfl]
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub
        ((hc (n + 1)).intervalIntegrable _ _) ((hc n).intervalIntegrable _ _)]
    rw [heq]
    have key := intervalIntegral.norm_integral_le_abs_of_norm_le
      (f := fun s => X s (pic X y₀ (n + 1) s) - X s (pic X y₀ n s))
      (g := fun s : ℝ => L * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial))
      (a := 0) (b := t) (μ := volume)
      (by
        refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall ?_)
        intro s hs
        rw [Set.mem_uIoc] at hs
        have hst : |s| ≤ |t| := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact abs_le.2 ⟨by linarith [abs_nonneg t], h2.trans (le_abs_self t)⟩
          · exact abs_le.2 ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
        calc ‖X s (pic X y₀ (n + 1) s) - X s (pic X y₀ n s)‖
            ≤ L * ‖pic X y₀ (n + 1) s - pic X y₀ n s‖ := by
              rw [← dist_eq_norm, ← dist_eq_norm]; exact (hL s).dist_le_mul _ _
          _ ≤ L * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial) := by
              gcongr; exact ih s (hst.trans ht))
      ((by fun_prop : Continuous fun s : ℝ =>
        (L : ℝ) * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial)).intervalIntegrable _ _)
    refine key.trans (le_of_eq ?_)
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
    have hM0' : 0 ≤ M := hM0 0 (by simpa using (abs_nonneg t).trans ht)
    have hpos : ∀ s : ℝ, 0 ≤ (L : ℝ) * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial) :=
      fun s => by positivity
    rw [abs_of_nonneg (MeasureTheory.integral_nonneg hpos)]
    have e1 : (∫ s in Ι 0 t, (L : ℝ) * (M * L ^ n * |s| ^ (n + 1) / ((n + 1).factorial : ℝ))) =
        L * M * L ^ n / (n + 1).factorial * ∫ s in Ι 0 t, |s - 0| ^ (n + 1) := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext s; simp; ring
    rw [e1, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
    ring

/-- The Picard sum. -/
def sol (X : ℝ → E → E) (y₀ : E) (t : ℝ) : E :=
  y₀ + ∑' n, (pic X y₀ (n + 1) t - pic X y₀ n t)

lemma pic_eq_sum (y₀ : E) (N : ℕ) (t : ℝ) :
    pic X y₀ N t = y₀ + ∑ n ∈ Finset.range N, (pic X y₀ (n + 1) t - pic X y₀ n t) := by
  rw [Finset.sum_range_sub (fun n => pic X y₀ n t) N]; simp [pic]

/-- Local uniform convergence of the Picard iterates to the Picard sum. -/
lemma pic_tendstoUniformlyOn (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) (T : ℝ) :
    TendstoUniformlyOn (fun N t => pic X y₀ N t) (sol X y₀) atTop (Icc (-T) T) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    ((hX.comp (continuous_id.prodMk continuous_const)).continuousOn :
      ContinuousOn (fun s => X s y₀) (Icc (-T) T))
  set M := max M0 0
  have hM : ∀ s, |s| ≤ T → ‖X s y₀‖ ≤ M := fun s hs =>
    (hM0 s ⟨by linarith [neg_abs_le s], le_of_abs_le hs⟩).trans (le_max_left _ _)
  set T' := max T 0
  have hbound : ∀ n, ∀ t ∈ Icc (-T) T, ‖pic X y₀ (n + 1) t - pic X y₀ n t‖ ≤
      M * T' * (L * T') ^ n / n.factorial := by
    intro n t ht
    have htT : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    refine (pic_diff_bound hX hL y₀ hM n t htT).trans ?_
    have hT' : |t| ≤ T' := htT.trans (le_max_left _ _)
    have hM' : 0 ≤ M := le_max_right _ _
    have hf : (n.factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hfp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc M * L ^ n * |t| ^ (n + 1) / (n + 1).factorial
        ≤ M * L ^ n * T' ^ (n + 1) / (n + 1).factorial := by gcongr
      _ ≤ M * L ^ n * T' ^ (n + 1) / n.factorial := by
          apply div_le_div_of_nonneg_left (by positivity) hfp hf
      _ = M * T' * (L * T') ^ n / n.factorial := by ring
  have hsum : Summable fun n : ℕ => M * T' * (L * T') ^ n / n.factorial := by
    have := (Real.summable_pow_div_factorial ((L : ℝ) * T')).mul_left (M * T')
    exact this.congr fun n => by ring
  have hu := tendstoUniformlyOn_tsum_nat hsum hbound
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with N hN t ht
  rw [pic_eq_sum]; simp only [sol, dist_add_left]; exact hN t ht

lemma sol_continuous (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) : Continuous (sol X y₀) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc : ContinuousOn (sol X y₀) (Icc (-(|t| + 1)) (|t| + 1)) :=
    (pic_tendstoUniformlyOn hX hL y₀ (|t| + 1)).continuousOn
      (Frequently.of_forall fun n => (pic_continuous hX y₀ n).continuousOn)
  exact hc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

/-- The Picard sum satisfies the integral equation. -/
lemma sol_integral (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) (t : ℝ) :
    sol X y₀ t = y₀ + ∫ s in (0:ℝ)..t, X s (sol X y₀ s) := by
  set T := |t| + 1
  have hU := pic_tendstoUniformlyOn hX hL y₀ T
  have htT : t ∈ Icc (-T) T := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  -- left side: pointwise limit of `pic (n+1) t`
  have hlim1 : Tendsto (fun n => pic X y₀ (n + 1) t) atTop (𝓝 (sol X y₀ t)) :=
    (hU.tendsto_at htT).comp (tendsto_add_atTop_nat 1)
  -- right side: the integrals converge
  have hlim2 : Tendsto (fun n => y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s)) atTop
      (𝓝 (y₀ + ∫ s in (0:ℝ)..t, X s (sol X y₀ s))) := by
    refine tendsto_const_nhds.add ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (((L:ℝ) + 1) * (|t| + 1)) := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hU) _ hδ |> Filter.eventually_atTop.1
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub]
    · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => X s (pic X y₀ n s) - X s (sol X y₀ s))
        (C := (L:ℝ) * (ε / (((L:ℝ) + 1) * (|t| + 1)))) (fun s hs => by
          have hsT : s ∈ Icc (-T) T := by
            rw [Set.mem_uIoc] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨by linarith [abs_nonneg t], by linarith [le_abs_self t]⟩
            · exact ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
          calc ‖X s (pic X y₀ n s) - X s (sol X y₀ s)‖
              ≤ L * ‖pic X y₀ n s - sol X y₀ s‖ := by
                rw [← dist_eq_norm, ← dist_eq_norm]; exact (hL s).dist_le_mul _ _
            _ ≤ (L:ℝ) * (ε / (((L:ℝ) + 1) * (|t| + 1))) := by
                gcongr
                have := hN n hn s hsT
                rw [dist_comm, dist_eq_norm] at this; exact this.le)
      refine lt_of_le_of_lt hb ?_
      rw [sub_zero]
      set ℓ : ℝ := (L : ℝ)
      have hℓ : 0 ≤ ℓ := L.2
      have hD : 0 < (ℓ + 1) * (|t| + 1) := by positivity
      have hlt : ℓ * |t| < (ℓ + 1) * (|t| + 1) := by nlinarith [abs_nonneg t]
      calc ℓ * (ε / ((ℓ + 1) * (|t| + 1))) * |t|
          = ε * (ℓ * |t| / ((ℓ + 1) * (|t| + 1))) := by ring
        _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            rwa [div_lt_one hD]
        _ = ε := mul_one ε
    · exact ((hX.comp (continuous_id.prodMk (pic_continuous hX y₀ n))).intervalIntegrable _ _)
    · exact ((hX.comp (continuous_id.prodMk (sol_continuous hX hL y₀))).intervalIntegrable _ _)
  have heq : (fun n => pic X y₀ (n + 1) t) = fun n => y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s) :=
    rfl
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Global uniqueness of solutions. -/
theorem global_unique {L : ℝ≥0} (hL : ∀ t, LipschitzWith L (X t)) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (X t (f t)) t) (hg : ∀ t, HasDerivAt g (X t (g t)) t)
    {t₀ : ℝ} (h : f t₀ = g t₀) : f = g := by
  funext t
  have hmem : t ∈ Ioo (t₀ - |t - t₀| - 1) (t₀ + |t - t₀| + 1) :=
    ⟨by linarith [neg_abs_le (t - t₀)], by linarith [le_abs_self (t - t₀)]⟩
  have ht₀ : t₀ ∈ Ioo (t₀ - |t - t₀| - 1) (t₀ + |t - t₀| + 1) :=
    ⟨by linarith [abs_nonneg (t - t₀)], by linarith [abs_nonneg (t - t₀)]⟩
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => Set.univ) (K := L)
    (fun t _ => (hL t).lipschitzOnWith) ht₀ (fun t _ => ⟨hf t, trivial⟩)
    (fun t _ => ⟨hg t, trivial⟩) h hmem

/-- The time-`t` flow map from time `0`. -/
def flow (X : ℝ → E → E) (t : ℝ) (y : E) : E := sol X y t

lemma flow_zero (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y : E) : flow X 0 y = y := by
  simp only [flow]; rw [sol_integral hX hL y 0]; simp

lemma flow_hasDerivAt (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y : E) (t : ℝ) :
    HasDerivAt (fun t => flow X t y) (X t (flow X t y)) t := by
  have hc : Continuous fun s => X s (sol X y s) :=
    hX.comp (continuous_id.prodMk (sol_continuous hX hL y))
  have hd := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y
  have hfun : (fun t => y + ∫ s in (0:ℝ)..t, X s (sol X y s)) = sol X y :=
    funext fun t => (sol_integral hX hL y t).symm
  rw [hfun] at hd
  exact hd

/-- Any solution is the flow of its value at time `0`. -/
lemma eq_flow (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) {f : ℝ → E} (hf : ∀ t, HasDerivAt f (X t (f t)) t) (t : ℝ) :
    f t = flow X t (f 0) := by
  have := global_unique hL hf (flow_hasDerivAt hX hL (f 0)) (t₀ := 0)
    (by rw [flow_zero hX hL])
  exact congrFun this t

end

end GlobalFlow

end

section
-- from Scratch/SP.lean

/-!
# Blueprint Lemma 2.0b, step SP1: smoothness of superposition operators

For a compact space `α` and a `C^n` map `G : E → F` (with `E` finite dimensional), the
superposition operator `γ ↦ G ∘ γ` on `C(α, E)` is `C^n`. Its derivative at `γ` is the
pointwise application of `DG ∘ γ`.
-/

open Set Filter Topology Metric Asymptotics
open scoped ContDiff

universe u

namespace Superpose

noncomputable section

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Taylor estimate, uniform near a compact set. -/
lemma unif_taylor {G : E → F} (hG : ContDiff ℝ 1 G) {K : Set E} (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ v : E, ‖v‖ < δ →
      ‖G (x + v) - G x - fderiv ℝ G x v‖ ≤ ε * ‖v‖ := by
  intro ε hε
  set S := cthickening 1 K
  have hS : IsCompact S := hK.cthickening
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  obtain ⟨δ₀, hδ₀, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun x hx v hv => ?_⟩
  have hdiff : Differentiable ℝ G := hG.differentiable (by norm_num)
  set f : E → F := fun w => G w - fderiv ℝ G x w
  have hfd : ∀ w, HasFDerivAt f (fderiv ℝ G w - fderiv ℝ G x) w := fun w =>
    (hdiff w).hasFDerivAt.sub (fderiv ℝ G x).hasFDerivAt
  have hball : closedBall x ‖v‖ ⊆ S := by
    intro w hw
    refine Metric.mem_cthickening_of_dist_le w x 1 K hx ?_
    have := mem_closedBall.1 hw
    linarith [min_le_right δ₀ 1]
  have hbound : ∀ w ∈ closedBall x ‖v‖, ‖fderiv ℝ f w‖ ≤ ε := by
    intro w hw
    rw [(hfd w).fderiv]
    have hxS : x ∈ S := Metric.self_subset_cthickening K hx
    have hd : dist w x < δ₀ := lt_of_le_of_lt (mem_closedBall.1 hw)
      (lt_of_lt_of_le hv (min_le_left _ _))
    have := hU w (hball hw) x hxS hd
    rw [dist_eq_norm] at this
    exact this.le
  have hmv := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le (y := x + v)
    (fun w _ => (hfd w).differentiableAt) hbound (mem_closedBall_self (norm_nonneg v))
    (by simp [mem_closedBall, dist_eq_norm])
  have e1 : f (x + v) - f x = G (x + v) - G x - fderiv ℝ G x v := by
    simp only [f, map_add]; abel
  rw [e1, add_sub_cancel_left] at hmv
  exact hmv

/-- Superposition operator. -/
def N (G : E → F) (hG : Continuous G) (γ : C(α, E)) : C(α, F) :=
  (⟨G, hG⟩ : C(E, F)).comp γ

lemma N_apply (G : E → F) (hG : Continuous G) (γ : C(α, E)) (s : α) : N G hG γ s = G (γ s) := rfl

/-- Pointwise application `C(α, E →L F) × C(α, E) → C(α, F)`, as a bounded bilinear map. -/
def B : C(α, E →L[ℝ] F) →L[ℝ] C(α, E) →L[ℝ] C(α, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(α, E →L[ℝ] F)) (h : C(α, E)) =>
      (⟨fun s => A s (h s), A.continuous.clm_apply h.continuous⟩ : C(α, F)))
      (fun A A' h => by ext s; simp)
      (fun r A h => by ext s; simp)
      (fun A h h' => by ext s; simp)
      (fun r A h => by ext s; simp))
    1 (fun A h => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).2 fun s => ?_
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk]
      exact ((A s).le_opNorm (h s)).trans (mul_le_mul (A.norm_coe_le_norm s)
        (h.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _)))

lemma B_apply (A : C(α, E →L[ℝ] F)) (h : C(α, E)) (s : α) : B A h s = A s (h s) := rfl

lemma N_continuous {G : E → F} (hG : Continuous G) : Continuous (N (α := α) G hG) := by
  refine continuous_iff_continuousAt.2 fun γ₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hK : IsCompact (range γ₀) := isCompact_range γ₀.continuous
  have hS : IsCompact (cthickening 1 (range γ₀)) := hK.cthickening
  obtain ⟨δ₀, hδ₀, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hG.continuousOn) (ε / 2) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun γ hγ => ?_⟩
  have hpt : ∀ s, dist (γ s) (γ₀ s) < min δ₀ 1 := fun s =>
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist s) hγ
  have hle : dist (N G hG γ) (N G hG γ₀) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun s => ?_
    simp only [N_apply]
    have h0 : γ₀ s ∈ cthickening 1 (range γ₀) :=
      Metric.self_subset_cthickening _ ⟨s, rfl⟩
    have h1 : γ s ∈ cthickening 1 (range γ₀) :=
      Metric.mem_cthickening_of_dist_le _ (γ₀ s) 1 _ ⟨s, rfl⟩
        ((hpt s).le.trans (min_le_right _ _))
    exact (hU _ h1 _ h0 (lt_of_lt_of_le (hpt s) (min_le_left _ _))).le
  linarith

/-- The derivative of a superposition operator. -/
lemma N_hasFDerivAt {G : E → F} (hG : ContDiff ℝ 1 G) (γ₀ : C(α, E)) :
    HasFDerivAt (N G hG.continuous)
      (B (N (fderiv ℝ G) (hG.continuous_fderiv (by norm_num)) γ₀)) γ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hT⟩ := unif_taylor hG (isCompact_range γ₀.continuous) c hc
  filter_upwards [Metric.ball_mem_nhds (0 : C(α, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  simp only [ContinuousMap.sub_apply, N_apply, B_apply, ContinuousMap.add_apply]
  calc ‖G (γ₀ s + h s) - G (γ₀ s) - fderiv ℝ G (γ₀ s) (h s)‖ ≤ c * ‖h s‖ :=
        hT _ ⟨s, rfl⟩ _ (lt_of_le_of_lt (h.norm_coe_le_norm s) hh)
    _ ≤ c * ‖h‖ := by gcongr; exact h.norm_coe_le_norm s

/-- **SP1.** Superposition with a `C^n` map is `C^n`. -/
theorem N_contDiff : ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : ContDiff ℝ n G), ContDiff ℝ n (N (α := α) G hG.continuous) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ G hG
    exact contDiff_zero.2 (N_continuous hG.continuous)
  | succ n ih =>
    intro F _ _ G hG
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by
      have : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      simpa using this)
    have hDG : ContDiff ℝ n (fderiv ℝ G) := hG.fderiv_right (by push_cast; rfl)
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    have hG' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) G := hcast ▸ hG
    change ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (N G hG'.continuous)
    rw [hcast, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun γ => B (N (fderiv ℝ G) hDG.continuous γ), ?_, fun γ => ?_⟩
    · exact B.contDiff.comp (ih hDG)
    · exact N_hasFDerivAt hG1 γ

end

end Superpose

end

section
-- from Scratch/SF1.lean

/-!
# Blueprint Lemma 2.0b, steps SP2–SP3: the Volterra operator and invertibility

Paths are elements of `C(I, E)` with `I = [0,1]`. The Volterra operator integrates a path from `0`.
For a continuous family `A : C(I, E →L E)`, the operator `T = V ∘ (pointwise A)` satisfies
`‖Tⁿ‖ ≤ ‖A‖ⁿ / n!`, so `1 - T` is invertible.
-/

open Set Filter Topology MeasureTheory intervalIntegral unitInterval
open scoped ContDiff

namespace SmoothFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extension of a path on `[0,1]` to `ℝ` by clamping. -/
def ext (γ : C(I, E)) (s : ℝ) : E := γ (projIcc 0 1 zero_le_one s)

lemma ext_continuous (γ : C(I, E)) : Continuous (ext γ) :=
  γ.continuous.comp continuous_projIcc

lemma ext_coe (γ : C(I, E)) (t : I) : ext γ t = γ t := by
  simp [ext, projIcc_val]

lemma norm_ext_le (γ : C(I, E)) (s : ℝ) : ‖ext γ s‖ ≤ ‖γ‖ := γ.norm_coe_le_norm _

/-- The Volterra (integration) operator on paths. -/
def Vlin : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun γ := ⟨fun t => ∫ s in (0:ℝ)..(t : ℝ), ext γ s,
    (continuous_iff_continuousAt.2 fun t =>
      ((ext_continuous γ).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt).comp
        continuous_subtype_val⟩
  map_add' γ δ := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [← intervalIntegral.integral_add ((ext_continuous γ).intervalIntegrable _ _)
      ((ext_continuous δ).intervalIntegrable _ _)]
    rfl
  map_smul' r γ := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
    rw [← intervalIntegral.integral_smul]
    rfl

lemma Vlin_apply (γ : C(I, E)) (t : I) : Vlin γ t = ∫ s in (0:ℝ)..(t : ℝ), ext γ s := rfl

def V : C(I, E) →L[ℝ] C(I, E) :=
  Vlin.mkContinuous 1 fun γ => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
    rw [Vlin_apply]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := ‖γ‖) (f := ext γ) (fun s _ => norm_ext_le γ s)
    refine h.trans ?_
    have : |(t : ℝ) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
    nlinarith [norm_nonneg γ]

lemma V_apply (γ : C(I, E)) (t : I) : V γ t = ∫ s in (0:ℝ)..(t : ℝ), ext γ s := rfl

/-- The operator `T = V ∘ (pointwise A)`. -/
def T (A : C(I, E →L[ℝ] E)) : C(I, E) →L[ℝ] C(I, E) :=
  (V : C(I, E) →L[ℝ] C(I, E)).comp (Superpose.B A)

/-- Factorial bound for powers of `T`. -/
lemma T_pow_apply_le (A : C(I, E →L[ℝ] E)) (n : ℕ) (γ : C(I, E)) (t : I) :
    ‖((T A) ^ n) γ t‖ ≤ (‖A‖ * t) ^ n / n.factorial * ‖γ‖ := by
  induction n generalizing t with
  | zero => simp [γ.norm_coe_le_norm]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    simp only [T, ContinuousLinearMap.coe_comp', Function.comp_apply, V_apply]
    have hint : IntervalIntegrable (fun s : ℝ => ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖))
        volume 0 t := (by fun_prop : Continuous fun s : ℝ =>
          ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖)).intervalIntegrable _ _
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.2.1
      (f := ext (Superpose.B A ((T A ^ n) γ)))
      (g := fun s : ℝ => ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖))
      (Eventually.of_forall fun s hs => by
        have hs01 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans t.2.2⟩
        have hproj : projIcc (0:ℝ) 1 zero_le_one s = ⟨s, hs01⟩ := projIcc_of_mem _ hs01
        simp only [ext, hproj, Superpose.B_apply]
        calc ‖A ⟨s, hs01⟩ (((T A) ^ n) γ ⟨s, hs01⟩)‖
            ≤ ‖A ⟨s, hs01⟩‖ * ‖((T A) ^ n) γ ⟨s, hs01⟩‖ := (A _).le_opNorm _
          _ ≤ ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖) :=
              mul_le_mul (A.norm_coe_le_norm _) (ih ⟨s, hs01⟩) (norm_nonneg _)
                (by positivity))
      hint
    refine hb.trans (le_of_eq ?_)
    have e : (fun s : ℝ => ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖)) =
        fun s => (‖A‖ ^ (n + 1) / n.factorial * ‖γ‖) * s ^ n := by
      funext s; ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma T_pow_norm_le (A : C(I, E →L[ℝ] E)) (n : ℕ) :
    ‖(T A) ^ n‖ ≤ ‖A‖ ^ n / n.factorial := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun γ => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  refine (T_pow_apply_le A n γ t).trans ?_
  have hA : 0 ≤ ‖A‖ := by positivity
  have h1 : ‖A‖ * (t : ℝ) ≤ ‖A‖ := mul_le_of_le_one_right hA t.2.2
  have h0 : 0 ≤ ‖A‖ * (t : ℝ) := mul_nonneg hA t.2.1
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg γ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ h0 h1 n

/-- If some power of `T` has norm `< 1`, then `1 - T` is a unit. -/
lemma isUnit_one_sub {R : Type*} [NormedRing R] [HasSummableGeomSeries R] (x : R) (n : ℕ)
    (hn : ‖x ^ n‖ < 1) : IsUnit (1 - x) := by
  set u := Units.oneSub (x ^ n) hn
  set S := ∑ i ∈ Finset.range n, x ^ i
  have hu : (u : R) = 1 - x ^ n := rfl
  have h1 : (1 - x) * S = u := by rw [hu, mul_neg_geom_sum]
  have h2 : S * (1 - x) = u := by rw [hu, geom_sum_mul_neg]
  have hx : Commute x (x ^ n) := Commute.self_pow x n
  have hc : Commute (1 - x) (u : R) := by
    rw [hu]
    exact (Commute.one_left _).sub_left ((Commute.one_right x).sub_right hx)
  have hci := hc.units_inv_right
  refine isUnit_iff_exists.2 ⟨S * ↑u⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, h1, Units.mul_inv]
  · rw [mul_assoc, ← hci.eq, ← mul_assoc, h2, Units.mul_inv]

end

end SmoothFlow

end

section
-- from Scratch/SF2.lean

/-!
# Blueprint Lemma 2.0b, steps SP4–SP5: smooth dependence of the flow on the initial point

For a jointly `C^∞` field `X` that is globally Lipschitz in space, each flow map `y ↦ φ_t y`,
`t ∈ [0,1]`, is `C^∞`. Proof: the flow path is a zero of the `C^∞` map
`Ψ(y, γ) = γ - y - V(X(·, γ(·)))` on `E × C([0,1], E)`. Its partial derivative in `γ` is
`1 - V ∘ A`, which is invertible (SF1). The inverse function theorem therefore makes the path a
`C^∞` function of `y`, and evaluation at `t` is continuous linear.
-/

open Set Filter Topology MeasureTheory intervalIntegral unitInterval
open scoped ContDiff NNReal

universe u

namespace SmoothFlow

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma oneSubT_isUnit (A : C(I, E →L[ℝ] E)) : IsUnit (1 - T A) := by
  have ht := (Real.summable_pow_div_factorial ‖A‖).tendsto_atTop_zero
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  exact isUnit_one_sub (T A) n (lt_of_le_of_lt (T_pow_norm_le A n) hn)

/-- Constant paths. -/
def constL : E →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun y => ContinuousMap.const I y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun y => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)

lemma constL_apply (y : E) (t : I) : constL y t = y := rfl

/-- The graph path `t ↦ (t, γ t)`, as an affine map `P0 + Lin`. -/
def P0 : C(I, ℝ × E) := ⟨fun t => ((t : ℝ), 0), by fun_prop⟩

def Lin : C(I, E) →L[ℝ] C(I, ℝ × E) :=
  LinearMap.mkContinuous
    { toFun := fun γ => (⟨fun t => ((0 : ℝ), γ t), by fun_prop⟩ : C(I, ℝ × E))
      map_add' := fun γ δ => by ext t <;> simp
      map_smul' := fun r γ => by ext t <;> simp }
    1 (fun γ => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Prod.norm_def,
        norm_zero]
      exact max_le (norm_nonneg _) (γ.norm_coe_le_norm t))

lemma Lin_apply (γ : C(I, E)) (t : I) : Lin γ t = ((0 : ℝ), γ t) := rfl

lemma graph_apply (γ : C(I, E)) (t : I) :
    ((P0 (E := E)) + Lin γ) t = ((t : ℝ), γ t) := by
  rw [ContinuousMap.add_apply, Lin_apply]; simp [P0]

variable (X : ℝ → E → E)

/-- The field as a map on `ℝ × E`. -/
def G (p : ℝ × E) : E := X p.1 p.2

variable {X}

/-- The superposition `γ ↦ (t ↦ X(t, γ t))`. -/
def Nx (hG : Continuous (G X)) (γ : C(I, E)) : C(I, E) :=
  Superpose.N (G X) hG ((P0 (E := E)) + Lin γ)

lemma Nx_apply (hG : Continuous (G X)) (γ : C(I, E)) (t : I) : Nx hG γ t = X t (γ t) := by
  simp only [Nx, Superpose.N_apply, G]
  rw [graph_apply]

/-- The path-space map. -/
def Ψ (hG : Continuous (G X)) (q : E × C(I, E)) : C(I, E) :=
  q.2 - constL q.1 - V (Nx hG q.2)

def Φ (hG : Continuous (G X)) (q : E × C(I, E)) : E × C(I, E) := (q.1, Ψ hG q)

lemma contDiff_Φ (hG : ContDiff ℝ ∞ (G X)) : ContDiff ℝ ∞ (Φ hG.continuous) := by
  have hN : ContDiff ℝ ∞ (fun γ : C(I, E) => Nx hG.continuous γ) := by
    rw [contDiff_infty]
    intro n
    have := Superpose.N_contDiff (α := I) n (hG.of_le (by exact_mod_cast le_top))
    exact this.comp (contDiff_const.add (Lin (E := E)).contDiff)
  unfold Φ Ψ
  refine contDiff_fst.prodMk ?_
  exact (contDiff_snd.sub (constL.contDiff.comp contDiff_fst)).sub
    (V.contDiff.comp (hN.comp contDiff_snd))

/-- The linearization along a path. -/
def Afield (hG : ContDiff ℝ ∞ (G X)) (γ₀ : C(I, E)) : C(I, E →L[ℝ] E) :=
  ⟨fun t => (fderiv ℝ (G X) ((t : ℝ), γ₀ t)).comp (ContinuousLinearMap.inr ℝ ℝ E), by
    have hc : Continuous (fderiv ℝ (G X)) := hG.continuous_fderiv (by simp)
    exact (hc.comp (continuous_subtype_val.prodMk γ₀.continuous)).clm_comp continuous_const⟩

lemma hasFDerivAt_Nx (hG : ContDiff ℝ ∞ (G X)) (γ₀ : C(I, E)) :
    HasFDerivAt (Nx hG.continuous) (Superpose.B (Afield hG γ₀)) γ₀ := by
  have hG1 : ContDiff ℝ 1 (G X) := hG.of_le (by exact_mod_cast le_top)
  have h1 := Superpose.N_hasFDerivAt (α := I) hG1 ((P0 (E := E)) + Lin γ₀)
  have h2 : HasFDerivAt (fun γ : C(I, E) => (P0 (E := E)) + Lin γ) (Lin (E := E)) γ₀ :=
    ((Lin (E := E)).hasFDerivAt).const_add P0
  have := h1.comp γ₀ h2
  refine (this.congr_fderiv ?_ : HasFDerivAt (Nx hG.continuous) _ γ₀)
  refine ContinuousLinearMap.ext fun (h : C(I, E)) => ?_
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, Superpose.B_apply,
    Superpose.N_apply, Afield, ContinuousMap.coe_mk, ContinuousLinearMap.coe_comp']
  rw [graph_apply, Lin_apply]
  rfl

/-- The linearization of `Φ`. -/
def Φlin (A : C(I, E →L[ℝ] E)) : E × C(I, E) →L[ℝ] E × C(I, E) :=
  (ContinuousLinearMap.fst ℝ E C(I, E)).prod
    ((1 - T A).comp (ContinuousLinearMap.snd ℝ E C(I, E)) -
      (constL : E →L[ℝ] C(I, E)).comp (ContinuousLinearMap.fst ℝ E C(I, E)))

lemma hasFDerivAt_Φ (hG : ContDiff ℝ ∞ (G X)) (q : E × C(I, E)) :
    HasFDerivAt (Φ hG.continuous) (Φlin (Afield hG q.2)) q := by
  have hN := (hasFDerivAt_Nx hG q.2).comp q (hasFDerivAt_snd (p := q))
  have hV := (V : C(I, E) →L[ℝ] C(I, E)).hasFDerivAt.comp q hN
  have hc := (constL : E →L[ℝ] C(I, E)).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))
  have hΨ := ((hasFDerivAt_snd (p := q)).sub hc).sub hV
  have := (hasFDerivAt_fst (p := q)).prodMk hΨ
  refine (this.congr_fderiv ?_ : HasFDerivAt (Φ hG.continuous) _ q)
  refine ContinuousLinearMap.ext fun r => ?_
  simp only [Φlin, T, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.coe_sub', Pi.sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  congr 1
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply]
  abel

/-- `Φlin` is an isomorphism. -/
def ΦlinEquiv (A : C(I, E →L[ℝ] E)) : (E × C(I, E)) ≃L[ℝ] (E × C(I, E)) :=
  let u := (oneSubT_isUnit A).unit
  ContinuousLinearEquiv.equivOfInverse (Φlin A)
    ((ContinuousLinearMap.fst ℝ E C(I, E)).prod
      ((↑u⁻¹ : C(I, E) →L[ℝ] C(I, E)).comp ((ContinuousLinearMap.snd ℝ E C(I, E)) +
        (constL : E →L[ℝ] C(I, E)).comp (ContinuousLinearMap.fst ℝ E C(I, E)))))
    (fun r => by
      have hu : (u : C(I, E) →L[ℝ] C(I, E)) = 1 - T A := (oneSubT_isUnit A).unit_spec
      show (r.1, (↑u⁻¹ : C(I, E) →L[ℝ] C(I, E)) (((1 - T A) r.2 - constL r.1) + constL r.1)) = r
      rw [sub_add_cancel, ← hu, ← ContinuousLinearMap.mul_apply, Units.inv_mul,
        ContinuousLinearMap.one_apply])
    (fun r => by
      have hu : (u : C(I, E) →L[ℝ] C(I, E)) = 1 - T A := (oneSubT_isUnit A).unit_spec
      show (r.1, (1 - T A) ((↑u⁻¹ : C(I, E) →L[ℝ] C(I, E)) (r.2 + constL r.1)) - constL r.1) = r
      rw [← hu, ← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply,
        add_sub_cancel_right])

lemma ΦlinEquiv_coe (A : C(I, E →L[ℝ] E)) :
    ((ΦlinEquiv A : (E × C(I, E)) →L[ℝ] (E × C(I, E)))) = Φlin A := by
  ext r <;> rfl

variable {L : ℝ≥0}

/-- A path solving the integral equation on `[0,1]` is the flow. -/
lemma path_eq_flow (hX : Continuous fun p : ℝ × E => X p.1 p.2) (hL : ∀ t, LipschitzWith L (X t))
    (η : C(I, E)) (y : E) (hη : ∀ s : I, η s = y + ∫ r in (0:ℝ)..(s : ℝ), X r (ext η r)) :
    ∀ s : I, η s = GlobalFlow.flow X s y := by
  set F : ℝ → E := fun τ => y + ∫ r in (0:ℝ)..τ, X r (ext η r)
  have hc : Continuous fun r => X r (ext η r) := hX.comp (continuous_id.prodMk (ext_continuous η))
  have hF : ∀ τ, HasDerivAt F (X τ (ext η τ)) τ := fun τ =>
    (hc.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add y
  have hFη : ∀ τ ∈ Icc (0:ℝ) 1, F τ = ext η τ := by
    intro τ hτ
    have := hη ⟨τ, hτ⟩
    simp only [ext, projIcc_of_mem _ hτ] at this ⊢
    exact this.symm
  have hfl : ∀ τ, HasDerivAt (fun τ => GlobalFlow.flow X τ y) (X τ (GlobalFlow.flow X τ y)) τ :=
    GlobalFlow.flow_hasDerivAt hX hL y
  have heq := ODE_solution_unique_of_mem_Icc_right (v := X) (s := fun _ => Set.univ) (K := L)
    (a := 0) (b := 1) (f := F) (g := fun τ => GlobalFlow.flow X τ y)
    (fun t _ => (hL t).lipschitzOnWith)
    (continuous_iff_continuousAt.2 fun τ => (hF τ).continuousAt).continuousOn
    (fun τ hτ => by
      have := (hF τ).hasDerivWithinAt (s := Ici τ)
      rwa [← hFη τ ⟨hτ.1, hτ.2.le⟩] at this)
    (fun _ _ => trivial)
    (continuous_iff_continuousAt.2 fun τ => (hfl τ).continuousAt).continuousOn
    (fun τ _ => (hfl τ).hasDerivWithinAt) (fun _ _ => trivial)
    (by simp [F, GlobalFlow.flow_zero hX hL])
  intro s
  have h1 : F s = GlobalFlow.flow X s y := heq s.2
  rw [← h1, hFη s s.2, ext_coe]

lemma ext_Nx (hG : Continuous (G X)) (γ : C(I, E)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ext (Nx hG γ) r = X r (ext γ r) := by
  have h := Nx_apply hG γ ⟨r, hr⟩
  simp only [ext, projIcc_of_mem _ hr] at h ⊢
  exact h

/-- Integral form of the equation `Ψ = 0`. -/
lemma Ψ_eq_zero_iff (hG : Continuous (G X)) (q : E × C(I, E)) :
    Ψ hG q = 0 ↔ ∀ s : I, q.2 s = q.1 + ∫ r in (0:ℝ)..(s : ℝ), X r (ext q.2 r) := by
  have key : ∀ s : I, V (Nx hG q.2) s = ∫ r in (0:ℝ)..(s : ℝ), X r (ext q.2 r) := by
    intro s
    rw [V_apply]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le s.2.1] at hr
    exact ext_Nx hG q.2 ⟨hr.1, hr.2.trans s.2.2⟩
  constructor
  · intro h s
    have := congrArg (fun γ : C(I, E) => γ s) h
    simp only [Ψ, ContinuousMap.sub_apply, constL_apply, ContinuousMap.zero_apply, key] at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  · intro h
    ext s
    simp only [Ψ, ContinuousMap.sub_apply, constL_apply, ContinuousMap.zero_apply, key]
    rw [h s]; abel

/-- **Lemma 2.0b.** Each flow map `y ↦ φ_t y`, `t ∈ [0,1]`, is `C^∞`. -/
theorem flow_contDiff (hG : ContDiff ℝ ∞ (G X)) (hL : ∀ t, LipschitzWith L (X t)) (t : I) :
    ContDiff ℝ ∞ (GlobalFlow.flow X t) := by
  have hX : Continuous fun p : ℝ × E => X p.1 p.2 := hG.continuous
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  have hfc : ∀ y, Continuous fun s : ℝ => GlobalFlow.flow X s y := fun y =>
    continuous_iff_continuousAt.2 fun s => (GlobalFlow.flow_hasDerivAt hX hL y s).continuousAt
  set γ₀ : C(I, E) := ⟨fun s => GlobalFlow.flow X s y₀, (hfc y₀).comp continuous_subtype_val⟩
  have hΨ0 : Ψ hG.continuous (y₀, γ₀) = 0 := by
    rw [Ψ_eq_zero_iff]
    intro s
    show GlobalFlow.flow X s y₀ = y₀ + ∫ r in (0:ℝ)..(s : ℝ), X r (ext γ₀ r)
    have hc : Continuous fun r => X r (GlobalFlow.flow X r y₀) :=
      hX.comp (continuous_id.prodMk (hfc y₀))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => GlobalFlow.flow_hasDerivAt hX hL y₀ r) (hc.intervalIntegrable 0 s)
    rw [GlobalFlow.flow_zero hX hL] at hint
    have hcongr : (∫ r in (0:ℝ)..(s : ℝ), X r (ext γ₀ r)) =
        ∫ r in (0:ℝ)..(s : ℝ), X r (GlobalFlow.flow X r y₀) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le s.2.1] at hr
      have hr01 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans s.2.2⟩
      simp only [ext, projIcc_of_mem _ hr01]
      rfl
    rw [hcongr, hint]; abel
  set a : E × C(I, E) := (y₀, γ₀)
  set f := Φ hG.continuous
  set f' := ΦlinEquiv (Afield hG γ₀)
  have hf : ContDiffAt ℝ ∞ f a := (contDiff_Φ hG).contDiffAt
  have hf' : HasFDerivAt f (f' : (E × C(I, E)) →L[ℝ] (E × C(I, E))) a := by
    rw [ΦlinEquiv_coe]; exact hasFDerivAt_Φ hG a
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg := hf.to_localInverse hf' hn
  have hfa : f a = (y₀, 0) := by
    show (y₀, Ψ hG.continuous (y₀, γ₀)) = (y₀, 0); rw [hΨ0]
  have hright := (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  set g := hf.localInverse hf' hn
  have hι : Filter.Tendsto (fun y : E => ((y, 0) : E × C(I, E))) (𝓝 y₀) (𝓝 (f a)) := by
    rw [hfa]; exact (continuous_id.prodMk continuous_const).tendsto y₀
  have hev : ∀ᶠ y in 𝓝 y₀, f (g (y, 0)) = (y, 0) := hι.eventually hright
  have heq : (fun y => GlobalFlow.flow X t y) =ᶠ[𝓝 y₀]
      fun y => ContinuousMap.evalCLM ℝ t ((g (y, 0)).2) := by
    filter_upwards [hev] with y hy
    have h1 : (g (y, 0)).1 = y := congrArg Prod.fst hy
    have h2 : Ψ hG.continuous (g (y, 0)) = 0 := congrArg Prod.snd hy
    rw [Ψ_eq_zero_iff, h1] at h2
    exact (path_eq_flow hX hL _ y h2 t).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hgι : ContDiffAt ℝ ∞ (fun y : E => g (y, 0)) y₀ := by
    have hg' : ContDiffAt ℝ ∞ g ((y₀, 0) : E × C(I, E)) := by rw [← hfa]; exact hg
    exact hg'.comp y₀ (contDiff_id.prodMk contDiff_const).contDiffAt
  exact (ContinuousMap.evalCLM ℝ t).contDiff.contDiffAt.comp y₀
    (contDiff_snd.contDiffAt.comp y₀ hgι)

end

end SmoothFlow

end

section
-- from Scratch/SF3.lean

/-!
# Blueprint Lemma 2.0c, part 1: smooth clamps and Lipschitz bounds

* `clampF a b` is a smooth bounded function equal to the identity on `[a, b]`.
* A jointly smooth field with compact support in space, with time fed through a smooth clamp,
  is globally Lipschitz in space.
-/

open Set Filter Topology
open scoped ContDiff NNReal

namespace SmoothFlow

noncomputable section

local notation "sT" => Real.smoothTransition

/-- Smooth bump: `1` on `[a, b]`, `0` outside `[a - 1, b + 1]`. -/
def bump (a b : ℝ) (u : ℝ) : ℝ := sT (u - a + 1) * sT (b + 1 - u)

lemma bump_contDiff (a b : ℝ) : ContDiff ℝ ∞ (bump a b) := by
  unfold bump
  have h : ContDiff ℝ ∞ sT := Real.smoothTransition.contDiff
  exact (h.comp (contDiff_id.sub contDiff_const |>.add contDiff_const)).mul
    (h.comp (contDiff_const.sub contDiff_id))

lemma bump_eq_one {a b u : ℝ} (hu : u ∈ Icc a b) : bump a b u = 1 := by
  simp only [bump]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hu.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hu.2]), mul_one]

lemma bump_eq_zero_of_le {a b u : ℝ} (hu : u ≤ a - 1) : bump a b u = 0 := by
  simp only [bump]; rw [Real.smoothTransition.zero_of_nonpos (x := u - a + 1) (by linarith), zero_mul]

lemma bump_eq_zero_of_ge {a b u : ℝ} (hu : b + 1 ≤ u) : bump a b u = 0 := by
  simp only [bump]; rw [Real.smoothTransition.zero_of_nonpos (x := b + 1 - u) (by linarith), mul_zero]

lemma bump_nonneg (a b u : ℝ) : 0 ≤ bump a b u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump_le_one (a b u : ℝ) : bump a b u ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- Smooth clamp: the primitive of the bump, normalized to be the identity on `[a, b]`. -/
def clampF (a b : ℝ) (t : ℝ) : ℝ := a + ∫ u in a..t, bump a b u

lemma clampF_hasDerivAt (a b t : ℝ) : HasDerivAt (clampF a b) (bump a b t) t :=
  ((bump_contDiff a b).continuous.integral_hasStrictDerivAt a t).hasDerivAt.const_add a

lemma clampF_contDiff (a b : ℝ) : ContDiff ℝ ∞ (clampF a b) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
      (clampF_hasDerivAt a b t).continuousAt)
  | succ n _ =>
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun t => (clampF_hasDerivAt a b t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have : deriv (clampF a b) = bump a b := funext fun t => (clampF_hasDerivAt a b t).deriv
    rw [this]
    exact (bump_contDiff a b).of_le (by exact_mod_cast le_top)

lemma clampF_eq {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) : clampF a b t = t := by
  simp only [clampF]
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun u hu => by
    rw [uIcc_of_le ht.1] at hu
    exact bump_eq_one ⟨hu.1, hu.2.trans ht.2⟩)]
  simp

lemma clampF_mem (a b : ℝ) (hab : a ≤ b) (t : ℝ) : clampF a b t ∈ Icc (a - 1) (b + 1) := by
  have hm : Monotone (clampF a b) := monotone_of_deriv_nonneg
    (fun t => (clampF_hasDerivAt a b t).differentiableAt)
    (fun t => by rw [(clampF_hasDerivAt a b t).deriv]; exact bump_nonneg a b t)
  -- the integral of the bump is at most `1` outside `[a, b]` on each side
  have hlow : ∀ t ≤ a, a - 1 ≤ clampF a b t := by
    intro t ht
    simp only [clampF]
    rw [intervalIntegral.integral_symm]
    have : ∫ u in t..a, bump a b u ≤ 1 := by
      rcases le_or_gt (a - 1) t with h | h
      · calc ∫ u in t..a, bump a b u ≤ ∫ u in t..a, (1:ℝ) :=
              intervalIntegral.integral_mono_on ht
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = a - t := by simp
          _ ≤ 1 := by linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (b := a - 1)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)]
        have h0 : ∫ u in t..(a - 1), bump a b u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
            rw [uIcc_of_le h.le] at hu
            exact bump_eq_zero_of_le hu.2)]
          simp
        rw [h0, zero_add]
        calc ∫ u in (a - 1)..a, bump a b u ≤ ∫ u in (a - 1)..a, (1:ℝ) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = 1 := by simp
    linarith
  have hhigh : ∀ t ≥ b, clampF a b t ≤ b + 1 := by
    intro t ht
    have hb : clampF a b b = b := clampF_eq hab ⟨hab, le_rfl⟩
    have hsplit : clampF a b t = clampF a b b + ∫ u in b..t, bump a b u := by
      simp only [clampF]
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
        ((bump_contDiff a b).continuous.intervalIntegrable _ _)
        ((bump_contDiff a b).continuous.intervalIntegrable _ _)]
    rw [hsplit, hb]
    have : ∫ u in b..t, bump a b u ≤ 1 := by
      rcases le_or_gt t (b + 1) with h | h
      · calc ∫ u in b..t, bump a b u ≤ ∫ u in b..t, (1:ℝ) :=
              intervalIntegral.integral_mono_on ht
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = t - b := by simp
          _ ≤ 1 := by linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (b := b + 1)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)]
        have h0 : ∫ u in (b + 1)..t, bump a b u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
            rw [uIcc_of_le h.le] at hu
            exact bump_eq_zero_of_ge hu.1)]
          simp
        rw [h0, add_zero]
        calc ∫ u in b..(b + 1), bump a b u ≤ ∫ u in b..(b + 1), (1:ℝ) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = 1 := by simp
    linarith
  constructor
  · rcases le_total t a with h | h
    · exact hlow t h
    · exact (hlow a le_rfl).trans (hm h)
  · rcases le_total b t with h | h
    · exact hhigh t h
    · exact (hm h).trans (hhigh b le_rfl)

section Lip

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A `C¹` field with compact support in space is Lipschitz in space, uniformly for times in a
compact interval. -/
lemma lip_compact (F : ℝ × E → V) (hF : ContDiff ℝ 1 F) (a b R : ℝ)
    (hsupp : ∀ t x, R ≤ ‖x‖ → F (t, x) = 0) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith L (fun x => F (t, x)) := by
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set C' := max C 0
  refine ⟨⟨C', le_max_right _ _⟩, fun t ht => ?_⟩
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hslice : ∀ x, HasFDerivAt (fun x => F (t, x))
      ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := fun x =>
    (hdiff (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (hslice x).differentiableAt)
  intro x
  refine NNReal.coe_le_coe.1 ?_
  show ‖fderiv ℝ (fun x => F (t, x)) x‖ ≤ C'
  by_cases hx : ‖x‖ ≤ R
  · rw [(hslice x).fderiv]
    calc ‖(fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
        ≤ ‖fderiv ℝ F (t, x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C' * 1 := by
          apply mul_le_mul _ (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E) (norm_nonneg _)
            (le_max_right _ _)
          exact (hC (t, x) ⟨ht, by simpa using hx⟩).trans (le_max_left _ _)
      _ = C' := mul_one _
  · push Not at hx
    have hev : (fun x => F (t, x)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
      exact hsupp t z hz.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _

end Lip

end

end SmoothFlow

end

section
-- from Scratch/SF4.lean

/-!
# Blueprint Lemma 2.0c, part 2: the flow package for compactly supported smooth fields

For a jointly `C^∞` field `X` with compact support in space we use the time-clamped field
`Xc t = X (clampF 0 1 t)` and its global flow `flowC`. We prove:

* `flowC` solves `y' = X t y` for `t ∈ [0,1]`;
* `(t, y) ↦ flowC t y` is `C^∞` near `[0,1] × E` (parameter trick);
* every `flowC t`, `t ∈ [0,1]`, has a `C^∞` inverse (time-reversed field);
* first integrals are conserved, and odd fields have odd flows.
-/

open Set Filter Topology
open scoped ContDiff NNReal

universe u

namespace SmoothFlow

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Package

variable (X : ℝ → E → E)

/-- The time-clamped field. -/
def Xc (t : ℝ) (y : E) : E := X (clampF 0 1 t) y

/-- The flow of the clamped field. -/
def flowC (t : ℝ) (y : E) : E := GlobalFlow.flow (Xc X) t y

variable {X}

structure CField (X : ℝ → E → E) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (G X)
  supp : ∀ t y, R ≤ ‖y‖ → X t y = 0

variable {R : ℝ}

lemma Xc_smooth (hX : CField X R) : ContDiff ℝ ∞ (G (Xc X)) := by
  have : G (Xc X) = G X ∘ fun p : ℝ × E => (clampF 0 1 p.1, p.2) := rfl
  rw [this]
  exact hX.smooth.comp (((clampF_contDiff 0 1).comp contDiff_fst).prodMk contDiff_snd)

lemma Xc_cont (hX : CField X R) : Continuous fun p : ℝ × E => Xc X p.1 p.2 :=
  (Xc_smooth hX).continuous

lemma Xc_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : E) : Xc X t y = X t y := by
  simp [Xc, clampF_eq zero_le_one ht]

lemma Xc_lip (hX : CField X R) : ∃ L : ℝ≥0, ∀ t, LipschitzWith L (Xc X t) := by
  obtain ⟨L, hL⟩ := lip_compact (G X) (hX.smooth.of_le (by exact_mod_cast le_top)) (0 - 1) (1 + 1) R
    (fun t x hx => hX.supp t x hx)
  exact ⟨L, fun t => hL _ (clampF_mem 0 1 zero_le_one t)⟩

lemma flowC_hasDerivAt (hX : CField X R) (y : E) (t : ℝ) :
    HasDerivAt (fun t => flowC X t y) (Xc X t (flowC X t y)) t := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  exact GlobalFlow.flow_hasDerivAt (Xc_cont hX) hL y t

lemma flowC_zero (hX : CField X R) (y : E) : flowC X 0 y = y := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  exact GlobalFlow.flow_zero (Xc_cont hX) hL y

/-- Odd fields have odd flows. -/
lemma flowC_neg (hX : CField X R) (hodd : ∀ t y, X t (-y) = -X t y) (t : ℝ) (y : E) :
    flowC X t (-y) = -flowC X t y := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  have hsol : ∀ s, HasDerivAt (fun s => -flowC X s y) (Xc X s (-flowC X s y)) s := fun s => by
    have := (flowC_hasDerivAt hX y s).neg
    show HasDerivAt _ (X (clampF 0 1 s) (-flowC X s y)) s
    rw [hodd]; exact this
  have := GlobalFlow.eq_flow (Xc_cont hX) hL hsol t
  simp only [flowC_zero hX] at this
  exact this.symm

end Package

end

end SmoothFlow

end

section
-- from Scratch/SF5.lean

/-!
# Blueprint Lemma 2.0c, part 3: flows as diffeomorphisms; joint smoothness

* Time rescaling: every time-`T` map of a smooth, globally Lipschitz field is `C^∞`.
* The time-reversed field gives a two-sided inverse, which is again `C^∞`.
* For compactly supported fields, `(t, y) ↦ flowC X t y` is jointly `C^∞` (parameter trick).
-/

open Set Filter Topology
open scoped ContDiff NNReal

universe u

namespace SmoothFlow

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Rescale

variable {Y : ℝ → E → E} {L : ℝ≥0}

/-- Rescaled field `s ↦ T • Y (T s)`. -/
def resc (T : ℝ) (Y : ℝ → E → E) (s : ℝ) (y : E) : E := T • Y (T * s) y

lemma resc_smooth (T : ℝ) (hG : ContDiff ℝ ∞ (G Y)) : ContDiff ℝ ∞ (G (resc T Y)) := by
  have : G (resc T Y) = fun p : ℝ × E => T • G Y (T * p.1, p.2) := rfl
  rw [this]
  exact contDiff_const.smul (hG.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))

lemma lip_smul (c : ℝ) {f : E → E} (hf : LipschitzWith L f) :
    LipschitzWith (‖c‖₊ * L) (fun y => c • f y) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.dist_le_mul a b) (norm_nonneg c)

lemma resc_lip (T : ℝ) (hL : ∀ t, LipschitzWith L (Y t)) :
    ∀ s, LipschitzWith (‖T‖₊ * L) (resc T Y s) := fun s => lip_smul T (hL (T * s))

lemma flow_resc (hG : ContDiff ℝ ∞ (G Y)) (hL : ∀ t, LipschitzWith L (Y t)) (T s : ℝ) (y : E) :
    GlobalFlow.flow Y (T * s) y = GlobalFlow.flow (resc T Y) s y := by
  have hX : Continuous fun p : ℝ × E => Y p.1 p.2 := hG.continuous
  have hXr : Continuous fun p : ℝ × E => resc T Y p.1 p.2 := (resc_smooth T hG).continuous
  have hd : ∀ s, HasDerivAt (fun s => GlobalFlow.flow Y (T * s) y)
      (resc T Y s (GlobalFlow.flow Y (T * s) y)) s := fun s => by
    have h := (GlobalFlow.flow_hasDerivAt hX hL y (T * s)).scomp s
      ((hasDerivAt_id s).const_mul T)
    simp only [mul_one] at h
    exact h
  have := GlobalFlow.eq_flow hXr (resc_lip T hL) hd s
  simpa [GlobalFlow.flow_zero hX hL] using this

/-- Every time-`T` map is `C^∞`. -/
theorem flow_contDiff_all (hG : ContDiff ℝ ∞ (G Y)) (hL : ∀ t, LipschitzWith L (Y t)) (T : ℝ) :
    ContDiff ℝ ∞ (GlobalFlow.flow Y T) := by
  have h1 : GlobalFlow.flow Y T = GlobalFlow.flow (resc T Y) ((1 : unitInterval) : ℝ) := by
    funext y
    have := flow_resc hG hL T 1 y
    rw [mul_one] at this
    simpa using this
  rw [h1]
  exact flow_contDiff (resc_smooth T hG) (resc_lip T hL) 1

end Rescale

section Joint

variable {X : ℝ → E → E} {R : ℝ}

/-- `m(τ) = bump(τ) τ`: equal to `τ` on `[a, b]`, compactly supported. -/
def mcut (a b τ : ℝ) : ℝ := bump a b τ * τ

lemma mcut_contDiff (a b : ℝ) : ContDiff ℝ ∞ (mcut a b) :=
  (bump_contDiff a b).mul contDiff_id

lemma mcut_eq {a b τ : ℝ} (h : τ ∈ Icc a b) : mcut a b τ = τ := by
  simp [mcut, bump_eq_one h]

/-- The augmented field on `ℝ × E`, before clamping the time. -/
def augF (X : ℝ → E → E) (a b : ℝ) (q : ℝ × (ℝ × E)) : ℝ × E :=
  (0, mcut a b q.2.1 • Xc X (mcut a b q.2.1 * q.1) q.2.2)

/-- The augmented field. -/
def aug (X : ℝ → E → E) (a b : ℝ) (s : ℝ) (p : ℝ × E) : ℝ × E := augF X a b (clampF 0 1 s, p)

lemma augF_smooth (hX : CField X R) (a b : ℝ) : ContDiff ℝ ∞ (augF X a b) := by
  have hm : ContDiff ℝ ∞ fun q : ℝ × (ℝ × E) => mcut a b q.2.1 :=
    (mcut_contDiff a b).comp (contDiff_fst.comp contDiff_snd)
  have hXc := Xc_smooth hX
  refine contDiff_const.prodMk (hm.smul ?_)
  exact hXc.comp ((hm.mul contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))

lemma aug_smooth (hX : CField X R) (a b : ℝ) : ContDiff ℝ ∞ (G (aug X a b)) := by
  have : G (aug X a b) = augF X a b ∘ fun p : ℝ × (ℝ × E) => (clampF 0 1 p.1, p.2) := rfl
  rw [this]
  exact (augF_smooth hX a b).comp (((clampF_contDiff 0 1).comp contDiff_fst).prodMk contDiff_snd)

lemma aug_lip (hX : CField X R) (a b : ℝ) : ∃ L : ℝ≥0, ∀ s, LipschitzWith L (aug X a b s) := by
  set R' := max R (|a - 1| + |b + 1| + 1)
  have hsupp : ∀ (σ : ℝ) (p : ℝ × E), R' ≤ ‖p‖ → augF X a b (σ, p) = 0 := by
    intro σ p hp
    rw [Prod.norm_def] at hp
    simp only [augF]
    rcases le_max_iff.1 hp with h | h
    · -- `|τ|` is large, so the cutoff vanishes
      have hτ : R' ≤ |p.1| := by simpa [Real.norm_eq_abs] using h
      have hc : bump a b p.1 = 0 := by
        have h2 : |a - 1| + |b + 1| + 1 ≤ |p.1| := (le_max_right _ _).trans hτ
        rcases le_or_gt 0 p.1 with h0 | h0
        · rw [abs_of_nonneg h0] at h2
          exact bump_eq_zero_of_ge (by linarith [le_abs_self (b + 1), abs_nonneg (a - 1)])
        · rw [abs_of_neg h0] at h2
          exact bump_eq_zero_of_le (by linarith [neg_abs_le (a - 1), abs_nonneg (b + 1)])
      simp [mcut, hc]
    · have hy : R ≤ ‖p.2‖ := (le_max_left _ _).trans h
      simp [Xc, hX.supp _ _ hy]
  obtain ⟨L, hL⟩ := lip_compact (augF X a b) ((augF_smooth hX a b).of_le (by exact_mod_cast le_top))
    (0 - 1) (1 + 1) R' hsupp
  exact ⟨L, fun s => hL _ (clampF_mem 0 1 zero_le_one s)⟩

/-- The augmented flow computes the original flow at the time stored in the state. -/
lemma aug_flow (hX : CField X R) {a b τ : ℝ} (hτ : τ ∈ Icc a b) (y : E) :
    GlobalFlow.flow (aug X a b) 1 (τ, y) = (τ, flowC X τ y) := by
  obtain ⟨L, hL⟩ := aug_lip hX a b
  obtain ⟨L₀, hL₀⟩ := Xc_lip hX
  have hZ : Continuous fun p : ℝ × (ℝ × E) => aug X a b p.1 p.2 := (aug_smooth hX a b).continuous
  set P : ℝ → ℝ × E := fun s => (τ, flowC X (τ * s) y)
  have hP : ∀ s, HasDerivAt P ((0 : ℝ), τ • Xc X (τ * s) (flowC X (τ * s) y)) s := fun s => by
    have h := (flowC_hasDerivAt hX y (τ * s)).scomp s ((hasDerivAt_id s).const_mul τ)
    simp only [mul_one] at h
    exact (hasDerivAt_const s τ).prodMk h
  have hfl := GlobalFlow.flow_hasDerivAt hZ hL (τ, y)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := aug X a b) (s := fun _ => Set.univ) (K := L)
    (a := 0) (b := 1) (f := P) (g := fun s => GlobalFlow.flow (aug X a b) s (τ, y))
    (fun t _ => (hL t).lipschitzOnWith)
    (continuous_iff_continuousAt.2 fun s => (hP s).continuousAt).continuousOn
    (fun s hs => by
      have h1 := (hP s).hasDerivWithinAt (s := Ici s)
      have h2 : aug X a b s (P s) = ((0 : ℝ), τ • Xc X (τ * s) (flowC X (τ * s) y)) := by
        simp only [aug, augF, P, mcut_eq hτ, clampF_eq zero_le_one ⟨hs.1, hs.2.le⟩]
      rwa [h2])
    (fun _ _ => trivial)
    (continuous_iff_continuousAt.2 fun s => (hfl s).continuousAt).continuousOn
    (fun s _ => (hfl s).hasDerivWithinAt) (fun _ _ => trivial)
    (by simp [P, GlobalFlow.flow_zero hZ hL, flowC_zero hX])
  have := heq (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  simp only [P, mul_one] at this
  exact this.symm

/-- **Joint smoothness.** `(t, y) ↦ flowC X t y` is `C^∞` on `ℝ × E`. -/
theorem flowC_joint (hX : CField X R) : ContDiff ℝ ∞ fun p : ℝ × E => flowC X p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  set a := p₀.1 - 1
  set b := p₀.1 + 1
  obtain ⟨L, hL⟩ := aug_lip hX a b
  have hsm : ContDiff ℝ ∞ (GlobalFlow.flow (aug X a b) 1) := by
    have := flow_contDiff (aug_smooth hX a b) hL 1
    simpa using this
  have hev : (fun p : ℝ × E => flowC X p.1 p.2) =ᶠ[𝓝 p₀]
      fun p => (GlobalFlow.flow (aug X a b) 1 p).2 := by
    have hmem : Icc a b ×ˢ (univ : Set E) ∈ 𝓝 p₀ := by
      refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) univ_mem <;> simp [a, b]
    filter_upwards [hmem] with p hp
    have h := aug_flow hX hp.1 p.2
    rw [show ((p.1, p.2) : ℝ × E) = p from rfl] at h
    rw [h]
  exact (contDiff_snd.comp hsm).contDiffAt.congr_of_eventuallyEq hev

end Joint

end

end SmoothFlow

end

section
-- from Scratch/SF6.lean

/-!
# Blueprint Lemma 2.0d and the core of Lemma 2.2

* **Variational equation.** `w(t) = D_y φ_t(y) v` satisfies `w' = D X_t(φ_t y) w`.
* **Moser core.** Let `α` be a `C¹` family of covectors along a flow. If the Lie-derivative
  identity `(∂_t α + D_y α[X] ) w + α(DX w) = μ · α(w)` holds along the trajectory of `y` with
  `w = Dφ v`, then `α₁(φ₁ y)(Dφ₁ v) = exp(∫₀¹ μ) · α₀(y)(v)`.
-/

open Set Filter Topology
open scoped ContDiff NNReal

universe u

namespace SmoothFlow

noncomputable section

lemma natle' (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (n : ℕ∞) ≤ ⊤))

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : ℝ → E → E} {R : ℝ}

/-- The flow as a map on `ℝ × E`. -/
def Φf (X : ℝ → E → E) (p : ℝ × E) : E := flowC X p.1 p.2

lemma Φf_smooth (hX : CField X R) : ContDiff ℝ ∞ (Φf X) := flowC_joint hX

lemma Φf_hasFDerivAt (hX : CField X R) (p : ℝ × E) :
    HasFDerivAt (Φf X) (fderiv ℝ (Φf X) p) p :=
  ((Φf_smooth hX).differentiable (by simp) p).hasFDerivAt

/-- The time partial derivative of the flow is the field. -/
lemma Φf_partial_t (hX : CField X R) (p : ℝ × E) :
    fderiv ℝ (Φf X) p (1, 0) = Xc X p.1 (Φf X p) := by
  obtain ⟨t, y⟩ := p
  have hc : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h1 := (Φf_hasFDerivAt hX (t, y)).comp_hasDerivAt t hc
  exact h1.unique (flowC_hasDerivAt hX y t)

/-- Partial derivatives in space of a function on `ℝ × E`. -/
lemma partial_y {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (hf : Differentiable ℝ f) (t : ℝ) (y v : E) :
    fderiv ℝ (fun z => f (t, z)) y v = fderiv ℝ f (t, y) (0, v) := by
  have h := (hf (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  rw [show (f ∘ fun z => (t, z)) = fun z => f (t, z) from rfl] at h
  rw [h.fderiv]; rfl

lemma Φf_partial_y (hX : CField X R) (t : ℝ) (y v : E) :
    fderiv ℝ (flowC X t) y v = fderiv ℝ (Φf X) (t, y) (0, v) :=
  partial_y ((Φf_smooth hX).differentiable (by simp)) t y v

/-- Linearized flow. -/
def wf (X : ℝ → E → E) (y v : E) (t : ℝ) : E := fderiv ℝ (Φf X) (t, y) (0, v)

lemma wf_zero (hX : CField X R) (y v : E) : wf X y v 0 = v := by
  rw [wf, ← Φf_partial_y hX]
  have : flowC X 0 = id := funext fun z => flowC_zero hX z
  rw [this, fderiv_id]; rfl

/-- **Variational equation.** -/
theorem variational (hX : CField X R) (y v : E) (t : ℝ) :
    HasDerivAt (wf X y v) (fderiv ℝ (Xc X t) (Φf X (t, y)) (wf X y v t)) t := by
  have hs := Φf_smooth hX
  have h2 : ContDiff ℝ 2 (Φf X) := hs.of_le (natle' 2)
  have hD : Differentiable ℝ (fderiv ℝ (Φf X)) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set p : ℝ × E := (t, y)
  -- derivative of `t ↦ Dφ(t,y)`
  have hc : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h1 := (hD p).hasFDerivAt.comp_hasDerivAt t hc
  have h1' := h1.clm_apply (hasDerivAt_const t ((0 : ℝ), v))
  simp only [map_zero, add_zero] at h1'
  -- symmetry of the second derivative
  have hsym : IsSymmSndFDerivAt ℝ (Φf X) p :=
    hs.contDiffAt.isSymmSndFDerivAt (by simpa using natle' 2)
  have e1 : fderiv ℝ (fderiv ℝ (Φf X)) p ((1 : ℝ), (0 : E)) ((0 : ℝ), v) =
      fderiv ℝ (fderiv ℝ (Φf X)) p ((0 : ℝ), v) ((1 : ℝ), (0 : E)) := hsym.eq _ _
  -- differentiate the identity `Dφ(q)(1,0) = X(q.1, φ q)` in the direction `(0, v)`
  have hG : Differentiable ℝ (G (Xc X)) := (Xc_smooth hX).differentiable (by simp)
  have hA : HasFDerivAt (fun q : ℝ × E => fderiv ℝ (Φf X) q ((1 : ℝ), (0 : E)))
      ((fderiv ℝ (Φf X) p).comp 0 + (fderiv ℝ (fderiv ℝ (Φf X)) p).flip ((1 : ℝ), (0 : E))) p :=
    (hD p).hasFDerivAt.clm_apply (hasFDerivAt_const _ p)
  have hB : HasFDerivAt (fun q : ℝ × E => G (Xc X) (q.1, Φf X q))
      ((fderiv ℝ (G (Xc X)) (p.1, Φf X p)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ (Φf X) p))) p :=
    (hG _).hasFDerivAt.comp p (hasFDerivAt_fst.prodMk (Φf_hasFDerivAt hX p))
  have hfun : (fun q : ℝ × E => fderiv ℝ (Φf X) q ((1 : ℝ), (0 : E))) =
      fun q => G (Xc X) (q.1, Φf X q) := funext fun q => Φf_partial_t hX q
  rw [hfun] at hA
  have e2 := congrArg (fun L : (ℝ × E) →L[ℝ] E => L ((0 : ℝ), v)) (hA.unique hB)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst'] at e2
  -- `D_y X_t (φ) w = DG (t, φ) (0, w)`
  have e3 := partial_y hG t (Φf X p) (wf X y v t)
  have e4 : (fun z => G (Xc X) (t, z)) = Xc X t := rfl
  rw [e4] at e3
  have hfin : fderiv ℝ (Xc X t) (Φf X (t, y)) (wf X y v t) =
      fderiv ℝ (fderiv ℝ (Φf X)) p ((1 : ℝ), (0 : E)) ((0 : ℝ), v) := by
    rw [e3, e1, e2]; rfl
  rw [hfin]
  exact h1'

/-- **Moser core.** -/
theorem moser_core (hX : CField X R) (α : ℝ × E → (E →L[ℝ] ℝ)) (hα : ContDiff ℝ 1 α)
    (μ : ℝ → ℝ) (hμ : Continuous μ) (y v : E)
    (hmos : ∀ t ∈ Icc (0:ℝ) 1,
      fderiv ℝ α (t, Φf X (t, y)) ((1 : ℝ), Xc X t (Φf X (t, y))) (wf X y v t)
        + α (t, Φf X (t, y)) (fderiv ℝ (Xc X t) (Φf X (t, y)) (wf X y v t))
        = μ t * α (t, Φf X (t, y)) (wf X y v t)) :
    α (1, flowC X 1 y) (fderiv ℝ (flowC X 1) y v) =
      Real.exp (∫ s in (0:ℝ)..1, μ s) * α (0, y) v := by
  have hαd : Differentiable ℝ α := hα.differentiable (by norm_num)
  set a : ℝ → ℝ := fun t => α (t, Φf X (t, y)) (wf X y v t)
  have hpath : ∀ t, HasDerivAt (fun s : ℝ => ((s, Φf X (s, y)) : ℝ × E))
      ((1 : ℝ), Xc X t (Φf X (t, y))) t := fun t =>
    (hasDerivAt_id t).prodMk (flowC_hasDerivAt hX y t)
  have ha : ∀ t, HasDerivAt a
      (fderiv ℝ α (t, Φf X (t, y)) ((1 : ℝ), Xc X t (Φf X (t, y))) (wf X y v t)
        + α (t, Φf X (t, y)) (fderiv ℝ (Xc X t) (Φf X (t, y)) (wf X y v t))) t := fun t => by
    have hc := (hαd _).hasFDerivAt.comp_hasDerivAt t (hpath t)
    exact hc.clm_apply (variational hX y v t)
  set g : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, μ s
  have hg : ∀ t, HasDerivAt g (μ t) t := fun t =>
    (hμ.integral_hasStrictDerivAt 0 t).hasDerivAt
  set b : ℝ → ℝ := fun t => Real.exp (-g t) * a t
  have hb : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt b 0 t := by
    intro t ht
    have h := ((hg t).neg.exp).mul (ha t)
    rw [hmos t ht] at h
    have e : Real.exp ((-g) t) * -μ t * a t +
        Real.exp ((-g) t) * (μ t * (α (t, Φf X (t, y))) (wf X y v t)) = 0 := by
      simp only [a]; ring
    rw [e] at h
    exact h
  have hbc : ContinuousOn b (Icc 0 1) := fun t ht => (hb t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hbc
    (fun t ht => (hb t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  have ha0 : a 0 = α (0, y) v := by
    simp only [a, wf_zero hX]
    rw [show Φf X (0, y) = y from flowC_zero hX y]
  have ha1 : a 1 = α (1, flowC X 1 y) (fderiv ℝ (flowC X 1) y v) := by
    simp only [a, wf, Φf_partial_y hX]; rfl
  simp only [b, hg0, neg_zero, Real.exp_zero, one_mul] at hconst
  rw [← ha1, ← ha0, ← hconst, ← mul_assoc, ← Real.exp_add]
  rw [show g 1 = ∫ s in (0:ℝ)..1, μ s from rfl, add_neg_cancel, Real.exp_zero, one_mul]
end

end SmoothFlow

end

section
-- from Scratch/SF7.lean

/-!
# Blueprint Lemma 2.0e: sphere-tangent fields on `Phase`

From a field `W` that is smooth on the shell `1/2 ≤ |y|² ≤ 3/2`, we build the compactly supported
field `X t y = χ(|y|²) · P_y (W t y)` (`P_y` the orthogonal projection onto `y^⊥`), which is
everywhere orthogonal to `y`. Its flow preserves every round sphere, tangent vectors and (for odd
`W`) commutes with the antipodal map. If `W` is tangent along `S³`, then `X = W` on `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

lemma nrm_eq (y : Phase) : nrm y = zNormSq y + wNormSq y := by
  simp only [nrm, phaseDot, zNormSq, wNormSq]; ring

lemma mem_sphere_iff (y : Phase) : y ∈ unitThreeSphere ↔ nrm y = 1 := by
  rw [nrm_eq]; rfl

lemma phaseDot_contDiff : ContDiff ℝ ∞ fun p : Phase × Phase => phaseDot p.1 p.2 := by
  unfold phaseDot; fun_prop

lemma nrm_contDiff : ContDiff ℝ ∞ nrm := by
  unfold nrm phaseDot; fun_prop

lemma nrm_nonneg (y : Phase) : 0 ≤ nrm y := by
  simp only [nrm, phaseDot]
  nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
    mul_self_nonneg (y 3)]

lemma norm_sq_le_nrm (y : Phase) : ‖y‖ ^ 2 ≤ nrm y := by
  have h : ‖y‖ ≤ Real.sqrt (nrm y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp [nrm, phaseDot] <;>
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  calc ‖y‖ ^ 2 ≤ Real.sqrt (nrm y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = nrm y := Real.sq_sqrt (nrm_nonneg y)

lemma phaseDot_smul_right (y w : Phase) (c : ℝ) : phaseDot y (c • w) = c * phaseDot y w := by
  simp only [phaseDot, Pi.smul_apply, smul_eq_mul]; ring

lemma phaseDot_sub_right (y w w' : Phase) : phaseDot y (w - w') = phaseDot y w - phaseDot y w' := by
  simp only [phaseDot, Pi.sub_apply]; ring

lemma phaseDot_neg_left (y w : Phase) : phaseDot (-y) w = -phaseDot y w := by
  simp only [phaseDot, Pi.neg_apply]; ring

lemma phaseDot_neg_right (y w : Phase) : phaseDot y (-w) = -phaseDot y w := by
  simp only [phaseDot, Pi.neg_apply]; ring

/-- The shell cutoff: `1` at `s = 1`, `0` for `s ≤ 1/2` and `s ≥ 3/2`. -/
def χ (s : ℝ) : ℝ := bump 2 2 (2 * s)

lemma χ_contDiff : ContDiff ℝ ∞ χ := (bump_contDiff 2 2).comp (contDiff_const.mul contDiff_id)

lemma χ_one : χ 1 = 1 := bump_eq_one (by norm_num)

lemma χ_low {s : ℝ} (h : s ≤ 1 / 2) : χ s = 0 := bump_eq_zero_of_le (by linarith)

lemma χ_high {s : ℝ} (h : 3 / 2 ≤ s) : χ s = 0 := bump_eq_zero_of_ge (by linarith)

/-- Orthogonal projection onto `y^⊥`. -/
def P (y w : Phase) : Phase := w - (phaseDot y w / nrm y) • y

lemma phaseDot_P (y w : Phase) (hy : nrm y ≠ 0) : phaseDot y (P y w) = 0 := by
  rw [P, phaseDot_sub_right, phaseDot_smul_right]
  change phaseDot y w - phaseDot y w / nrm y * nrm y = 0
  field_simp; ring

lemma P_of_perp (y w : Phase) (h : phaseDot y w = 0) : P y w = w := by
  simp [P, h]

lemma P_neg (y w : Phase) : P (-y) (-w) = -P y w := by
  have h1 : phaseDot (-y) (-w) = phaseDot y w := by
    rw [phaseDot_neg_left, phaseDot_neg_right, neg_neg]
  have h2 : nrm (-y) = nrm y := by
    simp only [nrm]; rw [phaseDot_neg_left, phaseDot_neg_right, neg_neg]
  rw [P, P, h1, h2, smul_neg, sub_neg_eq_add]; abel

/-- The extended field. -/
def extend (W : ℝ → Phase → Phase) (t : ℝ) (y : Phase) : Phase := χ (nrm y) • P y (W t y)

variable {W : ℝ → Phase → Phase}

lemma extend_perp (t : ℝ) (y : Phase) : phaseDot y (extend W t y) = 0 := by
  rw [extend, phaseDot_smul_right]
  by_cases hy : nrm y = 0
  · simp [hy, χ_low (by norm_num : (0:ℝ) ≤ 1 / 2)]
  · rw [phaseDot_P y _ hy, mul_zero]

lemma extend_eq {t : ℝ} {y : Phase} (hy : nrm y = 1) (hW : phaseDot y (W t y) = 0) :
    extend W t y = W t y := by
  rw [extend, hy, χ_one, one_smul, P_of_perp _ _ hW]

lemma extend_odd (hodd : ∀ t y, W t (-y) = -W t y) (t : ℝ) (y : Phase) :
    extend W t (-y) = -extend W t y := by
  have : nrm (-y) = nrm y := by simp [nrm, phaseDot_neg_left, phaseDot_neg_right]
  rw [extend, extend, this, hodd, P_neg, smul_neg]

lemma extend_smooth (hW : ∀ p : ℝ × Phase, nrm p.2 ∈ Icc (1/2 : ℝ) (3/2) → ContDiffAt ℝ ∞ (G W) p) :
    ContDiff ℝ ∞ (G (extend W)) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hn : Continuous fun q : ℝ × Phase => nrm q.2 := nrm_contDiff.continuous.comp continuous_snd
  rcases lt_or_ge (nrm p.2) (1/2) with h | h
  · have hev : G (extend W) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt hn continuous_const).mem_nhds h] with q hq
      simp [G, extend, χ_low hq.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  rcases lt_or_ge (3/2) (nrm p.2) with h' | h'
  · have hev : G (extend W) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const hn).mem_nhds h'] with q hq
      simp [G, extend, χ_high hq.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  have hWp := hW p ⟨h, h'⟩
  have hpos : nrm p.2 ≠ 0 := by linarith
  have hnr : ContDiffAt ℝ ∞ (fun q : ℝ × Phase => nrm q.2) p :=
    (nrm_contDiff.comp contDiff_snd).contDiffAt
  have hdot : ContDiffAt ℝ ∞ (fun q : ℝ × Phase => phaseDot q.2 (W q.1 q.2)) p :=
    phaseDot_contDiff.contDiffAt.comp p (contDiffAt_snd.prodMk hWp)
  have hP : ContDiffAt ℝ ∞ (fun q : ℝ × Phase => P q.2 (W q.1 q.2)) p :=
    hWp.sub ((hdot.div hnr hpos).smul contDiffAt_snd)
  exact (χ_contDiff.contDiffAt.comp p hnr).smul hP

lemma extend_supp (t : ℝ) (y : Phase) (hy : 2 ≤ ‖y‖) : extend W t y = 0 := by
  have : 3 / 2 ≤ nrm y := by nlinarith [norm_sq_le_nrm y]
  simp [extend, χ_high this]

lemma extend_cfield (hW : ∀ p : ℝ × Phase, nrm p.2 ∈ Icc (1/2 : ℝ) (3/2) → ContDiffAt ℝ ∞ (G W) p) :
    CField (extend W) 2 :=
  ⟨extend_smooth hW, extend_supp⟩

/-! ### Flows of fields orthogonal to the position vector -/

/-- `2 ⟨y, ·⟩`, the derivative of `nrm`. -/
lemma nrm_hasDerivAt_comp {c : ℝ → Phase} {c' : Phase} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => nrm (c s)) (2 * phaseDot (c t) c') t := by
  have hi : ∀ i, HasDerivAt (fun s => c s i) (c' i) t := fun i => (hasDerivAt_pi.1 hc) i
  have := (((hi 0).mul (hi 0)).add ((hi 1).mul (hi 1))).add ((hi 2).mul (hi 2)) |>.add
    ((hi 3).mul (hi 3))
  have e2 : c' 0 * c t 0 + c t 0 * c' 0 + (c' 1 * c t 1 + c t 1 * c' 1) +
      (c' 2 * c t 2 + c t 2 * c' 2) + (c' 3 * c t 3 + c t 3 * c' 3) = 2 * phaseDot (c t) c' := by
    simp only [phaseDot]; ring
  rw [e2] at this
  exact this

variable {X : ℝ → Phase → Phase} {R : ℝ}

lemma flowC_nrm (hX : CField X R) (hT : ∀ t y, phaseDot y (X t y) = 0) (t : ℝ) (y : Phase) :
    nrm (flowC X t y) = nrm y := by
  have hd : ∀ s, HasDerivAt (fun s => nrm (flowC X s y)) 0 s := fun s => by
    have := nrm_hasDerivAt_comp (flowC_hasDerivAt hX y s)
    rwa [show Xc X s (flowC X s y) = X (clampF 0 1 s) (flowC X s y) from rfl, hT, mul_zero]
      at this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [this, flowC_zero hX]

lemma flowC_contDiff' (hX : CField X R) (t : ℝ) : ContDiff ℝ ∞ (flowC X t) := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  exact flow_contDiff_all (Xc_smooth hX) hL t

/-- Tangent vectors are preserved: `⟨φ y, Dφ v⟩ = ⟨y, v⟩`. -/
lemma flowC_dot (hX : CField X R) (hT : ∀ t y, phaseDot y (X t y) = 0) (t : ℝ) (y v : Phase) :
    phaseDot (flowC X t y) (fderiv ℝ (flowC X t) y v) = phaseDot y v := by
  have hφ : Differentiable ℝ (flowC X t) := (flowC_contDiff' hX t).differentiable (by simp)
  set c : ℝ → Phase := fun s => y + s • v
  have hc : HasDerivAt c v 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
    simpa [c] using this
  have hc0 : c 0 = y := by simp [c]
  have h1 := nrm_hasDerivAt_comp
    (((hφ y).hasFDerivAt).comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm)
  have h2 := nrm_hasDerivAt_comp hc
  have heq : (fun s : ℝ => nrm ((flowC X t ∘ c) s)) = fun s => nrm (c s) :=
    funext fun s => flowC_nrm hX hT t _
  rw [heq] at h1
  have := h1.unique h2
  simp only [Function.comp_apply, hc0] at this
  linarith

end

end SphereFlow

end

section
-- from Scratch/SF8.lean

/-!
# Equivariant sphere contactomorphisms: group structure and flows

* Tangent vectors of `S³` are velocities of curves in `S³`.
* `escRefl`, `escComp`, `escSymm`: identity, composition and inverse.
* `escOfFlow`: the time-one map of a compactly supported, position-orthogonal, odd field whose
  flow is contact on `S³` is an `EquivariantSphereContactomorphism`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-! ### Curves in the sphere -/

lemma nrm_smul (c : ℝ) (z : Phase) : nrm (c • z) = c ^ 2 * nrm z := by
  simp only [nrm, phaseDot, Pi.smul_apply, smul_eq_mul]; ring

lemma nrm_neg (z : Phase) : nrm (-z) = nrm z := by
  simp only [nrm, phaseDot, Pi.neg_apply]; ring

lemma nrm_add_smul (y v : Phase) (s : ℝ) (h : phaseDot y v = 0) :
    nrm (y + s • v) = nrm y + s ^ 2 * nrm v := by
  simp only [nrm, phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (2 * s) * h

/-- A curve in `S³` through `y` with velocity `v ⊥ y`. -/
lemma sphere_curve {y v : Phase} (hy : y ∈ unitThreeSphere) (hv : phaseDot y v = 0) :
    ∃ c : ℝ → Phase, c 0 = y ∧ HasDerivAt c v 0 ∧ ∀ s, c s ∈ unitThreeSphere := by
  rw [mem_sphere_iff] at hy
  set n : ℝ → ℝ := fun s => nrm (y + s • v)
  have hn : ∀ s, n s = 1 + s ^ 2 * nrm v := fun s => by
    simp only [n]; rw [nrm_add_smul y v s hv, hy]
  have hnpos : ∀ s, 0 < n s := fun s => by
    rw [hn]; nlinarith [nrm_nonneg v, sq_nonneg s]
  set g : ℝ → ℝ := fun s => (Real.sqrt (n s))⁻¹
  refine ⟨fun s => g s • (y + s • v), ?_, ?_, fun s => ?_⟩
  · simp [g, n, hy]
  · have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
    have hnd : HasDerivAt n 0 0 := by
      have := nrm_hasDerivAt_comp hl
      simpa [hv] using this
    have hsq := hnd.sqrt (hnpos 0).ne'
    have hinv := hsq.inv (Real.sqrt_pos.2 (hnpos 0)).ne'
    have := hinv.smul hl
    have hg0 : g 0 = 1 := by simp [g, n, hy]
    simp only [zero_div, neg_zero] at this
    have key : HasDerivAt (fun s => g s • (y + s • v)) (g 0 • v + (0:ℝ) • (y + (0:ℝ) • v)) 0 :=
      this
    have e : g 0 • v + (0:ℝ) • (y + (0:ℝ) • v) = v := by rw [hg0]; simp
    rw [e] at key
    exact key
  · rw [mem_sphere_iff, nrm_smul]
    have h1 : nrm (y + s • v) = n s := rfl
    rw [h1, inv_pow, Real.sq_sqrt (hnpos s).le, inv_mul_cancel₀ (hnpos s).ne']

/-! ### Group structure -/

/-! ### Flows -/

variable {X : ℝ → Phase → Phase} {R : ℝ}

end

end SphereFlow

end

section
-- from Scratch/SF9.lean

/-!
# Contact criterion for flows on `S³`

If a compactly supported, position-orthogonal field `X` satisfies, at sphere points and for
tangent vectors `w`, the infinitesimal identity

  `λ_{X(t,z)}(w) + λ_z(DX_t(z) w) = μ(t,z) · λ_z(w)`

(the coordinate form of `L_X λ = μ λ`), then its time-one map is contact on `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- The radial contact form as a bilinear map. -/
def lamLin : Phase →ₗ[ℝ] Phase →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y w => phaseRadialContact y w)
    (fun a b w => by simp only [phaseRadialContact, phaseSymplecticForm, Pi.add_apply]; ring)
    (fun c a w => by
      simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring)
    (fun y a b => by simp only [phaseRadialContact, phaseSymplecticForm, Pi.add_apply]; ring)
    (fun c y a => by
      simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring)

def lamL : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Phase →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Phase →L[ℝ] ℝ)).toLinearMap ∘ₗ
      lamLin)

lemma lamL_apply (y w : Phase) : lamL y w = phaseRadialContact y w := rfl

variable {X : ℝ → Phase → Phase} {R : ℝ}

lemma Xc_eq_fun {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Xc X t = X t :=
  funext fun y => Xc_eq ht y

end

end SphereFlow

end

section
-- from Scratch/SF10.lean

/-!
# Contact Hamiltonian flows on `S³`

For a jointly smooth time-dependent Hamiltonian `H`, the field

  `X_H = -J ∇H - (2H - ⟨y, ∇H⟩) J y - ⟨∇H, J y⟩ y`

is tangent to `S³`, satisfies `λ(X_H) = H` there, and `L_{X_H} λ = μ λ` with
`μ = -2 ⟨∇H, J y⟩`. After the shell extension of SF7, its time-one map is an
`EquivariantSphereContactomorphism` whenever `H` is even in `y`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- The complex structure with `ω(a, b) = ⟨J a, b⟩`. -/
def Jm (v : Phase) : Phase := ![-v 2, -v 3, v 0, v 1]

lemma omega_eq (a b : Phase) : phaseSymplecticForm a b = phaseDot (Jm a) b := by
  simp only [phaseSymplecticForm, phaseDot, Jm]
  simp [Matrix.cons_val]; ring

lemma lam_eq (a b : Phase) : phaseRadialContact a b = -phaseDot (Jm a) b / 2 := by
  rw [phaseRadialContact, omega_eq]

lemma Jm_apply (v : Phase) : Jm v 0 = -v 2 ∧ Jm v 1 = -v 3 ∧ Jm v 2 = v 0 ∧ Jm v 3 = v 1 := by
  simp [Jm]

lemma Jm_neg (v : Phase) : Jm (-v) = -Jm v := by
  ext i; fin_cases i <;> simp [Jm]

lemma phaseDot_comm (u v : Phase) : phaseDot u v = phaseDot v u := by
  simp only [phaseDot]; ring

lemma phaseDot_add_right (y w w' : Phase) : phaseDot y (w + w') = phaseDot y w + phaseDot y w' := by
  simp only [phaseDot, Pi.add_apply]; ring

lemma Jm_contDiff : ContDiff ℝ ∞ Jm := by
  unfold Jm
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-! ### Gradients -/

/-! ### The Hamiltonian field -/

variable {H : ℝ → Phase → ℝ}

/-- Functions agreeing on `S³` have equal tangential derivatives. -/
lemma fderiv_eq_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Phase → F}
    {z w : Phase} (hz : z ∈ unitThreeSphere) (hw : phaseDot z w = 0)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hfg : ∀ y ∈ unitThreeSphere, f y = g y) : fderiv ℝ f z w = fderiv ℝ g z w := by
  obtain ⟨c, hc0, hc, hcS⟩ := sphere_curve hz hw
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm
  have h2 := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm
  have : f ∘ c = g ∘ c := funext fun s => hfg _ (hcS s)
  rw [this] at h1
  exact h1.unique h2

/-! ### The contactomorphism -/

end

end SphereFlow

end

section
-- from Scratch/SF11.lean

/-!
# Gray stability, part 1: the pointwise linear algebra

At `y ∈ S³` we use the orthonormal tangent frame `e₁ = J y`, `e₂ = K y`, `e₃ = L y`
(three anticommuting complex structures). For a covector `A = α_t(y)`, its time derivative
`Ad = ∂_t α_t(y)` and its spatial derivative `B = D_y α_t(y)` (a bilinear form) put

* `a_i = A e_i`, `d_i = Ad e_i`,
* `o₁ = dα(e₂,e₃)`, `o₂ = dα(e₃,e₁)`, `o₃ = dα(e₁,e₂)` where `dα(u,v) = B u v - B v u`,
* `κ = a · o` (nonzero iff `α_t` is contact at `y`),
* `x = (a × d) / κ`, `μ = (d · o) / κ`, `X = Σ x_i e_i`.

Then `X ⊥ y`, `A X = 0`, and `Ad w + dα(X, w) = μ · A w` for every `w ⊥ y`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

/-- Second complex structure. -/
def Km (v : Phase) : Phase := ![-v 1, v 0, v 3, -v 2]

/-- Third complex structure `L = J K`. -/
def Lm (v : Phase) : Phase := ![-v 3, v 2, -v 1, v 0]

lemma Km_apply (v : Phase) : Km v 0 = -v 1 ∧ Km v 1 = v 0 ∧ Km v 2 = v 3 ∧ Km v 3 = -v 2 := by
  simp [Km]

lemma Lm_apply (v : Phase) : Lm v 0 = -v 3 ∧ Lm v 1 = v 2 ∧ Lm v 2 = -v 1 ∧ Lm v 3 = v 0 := by
  simp [Lm]

lemma Km_neg (v : Phase) : Km (-v) = -Km v := by ext i; fin_cases i <;> simp [Km]
lemma Lm_neg (v : Phase) : Lm (-v) = -Lm v := by ext i; fin_cases i <;> simp [Lm]

lemma Km_contDiff : ContDiff ℝ ∞ Km := by
  unfold Km; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma Lm_contDiff : ContDiff ℝ ∞ Lm := by
  unfold Lm; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

/-- Frame expansion: `nrm y • w = ⟨w,y⟩ y + ⟨w,Jy⟩ Jy + ⟨w,Ky⟩ Ky + ⟨w,Ly⟩ Ly`. -/
lemma frame_expand (y w : Phase) :
    nrm y • w = phaseDot w y • y + phaseDot w (Jm y) • Jm y + phaseDot w (Km y) • Km y +
      phaseDot w (Lm y) • Lm y := by
  obtain ⟨j0, j1, j2, j3⟩ := Jm_apply y
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply y
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply y
  ext i
  fin_cases i <;>
    simp [nrm, phaseDot, j0, j1, j2, j3, k0, k1, k2, k3, l0, l1, l2, l3] <;> ring

lemma frame_perp (y : Phase) :
    phaseDot y (Jm y) = 0 ∧ phaseDot y (Km y) = 0 ∧ phaseDot y (Lm y) = 0 := by
  obtain ⟨j0, j1, j2, j3⟩ := Jm_apply y
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply y
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply y
  refine ⟨?_, ?_, ?_⟩ <;> simp only [phaseDot, j0, j1, j2, j3, k0, k1, k2, k3, l0, l1, l2, l3] <;>
    ring

/-- Tangent vectors expand in the frame. -/
lemma tangent_expand {y w : Phase} (hy : nrm y = 1) (hw : phaseDot y w = 0) :
    w = phaseDot w (Jm y) • Jm y + phaseDot w (Km y) • Km y + phaseDot w (Lm y) • Lm y := by
  have h := frame_expand y w
  rw [hy, one_smul, phaseDot_comm w y, hw, zero_smul, zero_add] at h
  exact h

/-! ### The Gray data -/

structure GrayIn where
  A : Phase →L[ℝ] ℝ
  Ad : Phase →L[ℝ] ℝ
  B : Phase →L[ℝ] Phase →L[ℝ] ℝ

namespace GrayIn

variable (g : GrayIn) (y : Phase)

def dα (u v : Phase) : ℝ := g.B u v - g.B v u

def a1 : ℝ := g.A (Jm y)
def a2 : ℝ := g.A (Km y)
def a3 : ℝ := g.A (Lm y)
def d1 : ℝ := g.Ad (Jm y)
def d2 : ℝ := g.Ad (Km y)
def d3 : ℝ := g.Ad (Lm y)
def o1 : ℝ := g.dα (Km y) (Lm y)
def o2 : ℝ := g.dα (Lm y) (Jm y)
def o3 : ℝ := g.dα (Jm y) (Km y)

/-- The contact quantity `α ∧ dα (e₁, e₂, e₃)`. -/
def κ : ℝ := g.a1 y * g.o1 y + g.a2 y * g.o2 y + g.a3 y * g.o3 y

def x1 : ℝ := (g.a2 y * g.d3 y - g.a3 y * g.d2 y) / g.κ y
def x2 : ℝ := (g.a3 y * g.d1 y - g.a1 y * g.d3 y) / g.κ y
def x3 : ℝ := (g.a1 y * g.d2 y - g.a2 y * g.d1 y) / g.κ y

/-- The Moser multiplier. -/
def μ : ℝ := (g.d1 y * g.o1 y + g.d2 y * g.o2 y + g.d3 y * g.o3 y) / g.κ y

/-- The Gray vector. -/
def X : Phase := g.x1 y • Jm y + g.x2 y • Km y + g.x3 y • Lm y

lemma X_perp : phaseDot y (g.X y) = 0 := by
  obtain ⟨h1, h2, h3⟩ := frame_perp y
  simp only [X, phaseDot_add_right, phaseDot_smul_right, h1, h2, h3]; ring

lemma A_X (hκ : g.κ y ≠ 0) : g.A (g.X y) = 0 := by
  simp only [X, map_add, map_smul, smul_eq_mul]
  change g.x1 y * g.a1 y + g.x2 y * g.a2 y + g.x3 y * g.a3 y = 0
  simp only [x1, x2, x3]
  field_simp
  ring

lemma dα_antisymm (u v : Phase) : g.dα u v = -g.dα v u := by simp [dα]

lemma dα_self (u : Phase) : g.dα u u = 0 := by simp [dα]

lemma dα_add_left (u u' v : Phase) : g.dα (u + u') v = g.dα u v + g.dα u' v := by
  simp only [dα, map_add, ContinuousLinearMap.add_apply]; ring

lemma dα_smul_left (c : ℝ) (u v : Phase) : g.dα (c • u) v = c * g.dα u v := by
  simp only [dα, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

lemma dα_add_right (u v v' : Phase) : g.dα u (v + v') = g.dα u v + g.dα u v' := by
  simp only [dα, map_add, ContinuousLinearMap.add_apply]; ring

lemma dα_smul_right (c : ℝ) (u v : Phase) : g.dα u (c • v) = c * g.dα u v := by
  simp only [dα, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

/-- The identity on frame vectors. -/
lemma identity_e1 (hκ : g.κ y ≠ 0) :
    g.Ad (Jm y) + g.dα (g.X y) (Jm y) = g.μ y * g.A (Jm y) := by
  simp only [X, dα_add_left, dα_smul_left, dα_self]
  rw [g.dα_antisymm (Km y) (Jm y)]
  change g.d1 y + (g.x1 y * 0 + g.x2 y * -g.o3 y + g.x3 y * g.o2 y) = g.μ y * g.a1 y
  · simp only [x1, x2, x3, μ, κ] at hκ ⊢
    field_simp
    ring

lemma identity_e2 (hκ : g.κ y ≠ 0) :
    g.Ad (Km y) + g.dα (g.X y) (Km y) = g.μ y * g.A (Km y) := by
  simp only [X, dα_add_left, dα_smul_left, dα_self]
  rw [g.dα_antisymm (Lm y) (Km y)]
  change g.d2 y + (g.x1 y * g.o3 y + g.x2 y * 0 + g.x3 y * -g.o1 y) = g.μ y * g.a2 y
  · simp only [x1, x2, x3, μ, κ] at hκ ⊢
    field_simp
    ring

lemma identity_e3 (hκ : g.κ y ≠ 0) :
    g.Ad (Lm y) + g.dα (g.X y) (Lm y) = g.μ y * g.A (Lm y) := by
  simp only [X, dα_add_left, dα_smul_left, dα_self]
  rw [g.dα_antisymm (Jm y) (Lm y)]
  change g.d3 y + (g.x1 y * -g.o2 y + g.x2 y * g.o1 y + g.x3 y * 0) = g.μ y * g.a3 y
  · simp only [x1, x2, x3, μ, κ] at hκ ⊢
    field_simp
    ring

/-- **Gray identity.** For tangent `w`: `Ad w + dα(X, w) = μ · A w`. -/
theorem identity (hy : nrm y = 1) (hκ : g.κ y ≠ 0) {w : Phase} (hw : phaseDot y w = 0) :
    g.Ad w + g.dα (g.X y) w = g.μ y * g.A w := by
  rw [tangent_expand hy hw]
  simp only [map_add, map_smul, smul_eq_mul, dα_add_right, dα_smul_right]
  have h1 := g.identity_e1 y hκ
  have h2 := g.identity_e2 y hκ
  have h3 := g.identity_e3 y hκ
  linear_combination (phaseDot w (Jm y)) * h1 + (phaseDot w (Km y)) * h2 +
    (phaseDot w (Lm y)) * h3

end GrayIn

end

end SphereFlow

end

section
-- from Scratch/SF12.lean

/-!
# Gray stability on `S³` (Blueprint Lemma 2.2, global form)

Let `α : ℝ × Phase → Phase →L ℝ` be a smooth family of ambient 1-forms whose restrictions to
`S³` are contact for every `t` (`κ ≠ 0`) and which are odd in `y`. Then the time-one map `φ` of
the (shell-extended, radially projected) Gray field satisfies, for `y ∈ S³` and `v ⊥ y`,

  `α₁(φ y)(Dφ v) = f(y) · α₀(y)(v)` with `f(y) > 0`,

and `φ` commutes with the antipodal map and preserves `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable (α : ℝ × Phase → (Phase →L[ℝ] ℝ))

/-- Gray data at a point. -/
def gin (p : ℝ × Phase) : GrayIn :=
  ⟨α p, fderiv ℝ α p (1, 0), (fderiv ℝ α p).comp (ContinuousLinearMap.inr ℝ ℝ Phase)⟩

/-- The Gray field, radially extended from `S³`. -/
def grayW (t : ℝ) (y : Phase) : Phase := (gin α (t, ν y)).X (ν y)

/-- The Gray multiplier. -/
def grayμ (p : ℝ × Phase) : ℝ := (gin α (p.1, ν p.2)).μ (ν p.2)

/-! ### Radial projection -/

lemma ν_of_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : ν y = y := by
  rw [mem_sphere_iff] at hy; simp [ν, hy]

lemma ν_mem {y : Phase} (hy : nrm y ≠ 0) : ν y ∈ unitThreeSphere := by
  rw [mem_sphere_iff, ν, nrm_smul, inv_pow, Real.sq_sqrt (nrm_nonneg y), inv_mul_cancel₀ hy]

lemma ν_neg (y : Phase) : ν (-y) = -ν y := by simp [ν, nrm_neg]

lemma ν_contDiffAt {y : Phase} (hy : nrm y ≠ 0) : ContDiffAt ℝ ∞ ν y := by
  have hpos : 0 < nrm y := lt_of_le_of_ne (nrm_nonneg y) (Ne.symm hy)
  have hs : ContDiffAt ℝ ∞ (fun z => Real.sqrt (nrm z)) y :=
    nrm_contDiff.contDiffAt.sqrt hy
  exact (hs.inv (Real.sqrt_pos.2 hpos).ne').smul contDiffAt_id

/-! ### Smoothness of the Gray vector -/

variable {α}

lemma ginX_eq (q : ℝ × Phase) : (gin α q).X q.2 =
    let cA := fun (u : Phase → Phase) => α q (u q.2)
    let cD := fun (u : Phase → Phase) => fderiv ℝ α q (1, 0) (u q.2)
    let cB := fun (u v : Phase → Phase) => fderiv ℝ α q (0, u q.2) (v q.2)
    let κf := cA Jm * (cB Km Lm - cB Lm Km) + cA Km * (cB Lm Jm - cB Jm Lm) +
      cA Lm * (cB Jm Km - cB Km Jm)
    ((cA Km * cD Lm - cA Lm * cD Km) / κf) • Jm q.2 +
      ((cA Lm * cD Jm - cA Jm * cD Lm) / κf) • Km q.2 +
      ((cA Jm * cD Km - cA Km * cD Jm) / κf) • Lm q.2 := rfl

lemma ginκ_eq (q : ℝ × Phase) : (gin α q).κ q.2 =
    α q (Jm q.2) * (fderiv ℝ α q (0, Km q.2) (Lm q.2) - fderiv ℝ α q (0, Lm q.2) (Km q.2)) +
    α q (Km q.2) * (fderiv ℝ α q (0, Lm q.2) (Jm q.2) - fderiv ℝ α q (0, Jm q.2) (Lm q.2)) +
    α q (Lm q.2) * (fderiv ℝ α q (0, Jm q.2) (Km q.2) - fderiv ℝ α q (0, Km q.2) (Jm q.2)) := rfl

lemma ginμ_eq (q : ℝ × Phase) : (gin α q).μ q.2 =
    (fderiv ℝ α q (1, 0) (Jm q.2) *
        (fderiv ℝ α q (0, Km q.2) (Lm q.2) - fderiv ℝ α q (0, Lm q.2) (Km q.2)) +
      fderiv ℝ α q (1, 0) (Km q.2) *
        (fderiv ℝ α q (0, Lm q.2) (Jm q.2) - fderiv ℝ α q (0, Jm q.2) (Lm q.2)) +
      fderiv ℝ α q (1, 0) (Lm q.2) *
        (fderiv ℝ α q (0, Jm q.2) (Km q.2) - fderiv ℝ α q (0, Km q.2) (Jm q.2))) /
    (gin α q).κ q.2 := rfl

section smooth

variable (hα : ContDiff ℝ ∞ α)
include hα

lemma cA_smooth {u : Phase → Phase} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun q : ℝ × Phase => α q (u q.2) :=
  hα.clm_apply (hu.comp contDiff_snd)

lemma cD_smooth {u : Phase → Phase} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun q : ℝ × Phase => fderiv ℝ α q (1, 0) (u q.2) :=
  (((contDiff_infty_iff_fderiv.1 hα).2).clm_apply contDiff_const).clm_apply (hu.comp contDiff_snd)

lemma cB_smooth {u v : Phase → Phase} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun q : ℝ × Phase => fderiv ℝ α q (0, u q.2) (v q.2) :=
  (((contDiff_infty_iff_fderiv.1 hα).2).clm_apply
    (contDiff_const.prodMk (hu.comp contDiff_snd))).clm_apply (hv.comp contDiff_snd)

lemma κ_smooth : ContDiff ℝ ∞ fun q : ℝ × Phase => (gin α q).κ q.2 := by
  have hJ := Jm_contDiff; have hK := Km_contDiff; have hL := Lm_contDiff
  simp only [ginκ_eq]
  exact (((cA_smooth hα hJ).mul ((cB_smooth hα hK hL).sub (cB_smooth hα hL hK))).add
    ((cA_smooth hα hK).mul ((cB_smooth hα hL hJ).sub (cB_smooth hα hJ hL)))).add
    ((cA_smooth hα hL).mul ((cB_smooth hα hJ hK).sub (cB_smooth hα hK hJ)))

lemma ginX_contDiffAt {q : ℝ × Phase} (hq : (gin α q).κ q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Phase => (gin α q).X q.2) q := by
  have hJ := Jm_contDiff; have hK := Km_contDiff; have hL := Lm_contDiff
  have hκ := (κ_smooth hα).contDiffAt (x := q)
  simp only [ginX_eq]
  simp only [ginκ_eq] at hκ hq
  have aJ := (cA_smooth hα hJ).contDiffAt (x := q)
  have aK := (cA_smooth hα hK).contDiffAt (x := q)
  have aL := (cA_smooth hα hL).contDiffAt (x := q)
  have dJ := (cD_smooth hα hJ).contDiffAt (x := q)
  have dK := (cD_smooth hα hK).contDiffAt (x := q)
  have dL := (cD_smooth hα hL).contDiffAt (x := q)
  have eJ := (hJ.comp contDiff_snd).contDiffAt (x := q)
  have eK := (hK.comp contDiff_snd).contDiffAt (x := q)
  have eL := (hL.comp contDiff_snd).contDiffAt (x := q)
  exact ((((aK.mul dL).sub (aL.mul dK)).div hκ hq).smul eJ).add
    ((((aL.mul dJ).sub (aJ.mul dL)).div hκ hq).smul eK) |>.add
    ((((aJ.mul dK).sub (aK.mul dJ)).div hκ hq).smul eL)

lemma ginμ_continuousAt {q : ℝ × Phase} (hq : (gin α q).κ q.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × Phase => (gin α q).μ q.2) q := by
  have hJ := Jm_contDiff; have hK := Km_contDiff; have hL := Lm_contDiff
  simp only [ginμ_eq]
  have hnum : Continuous fun q : ℝ × Phase =>
      fderiv ℝ α q (1, 0) (Jm q.2) *
          (fderiv ℝ α q (0, Km q.2) (Lm q.2) - fderiv ℝ α q (0, Lm q.2) (Km q.2)) +
        fderiv ℝ α q (1, 0) (Km q.2) *
          (fderiv ℝ α q (0, Lm q.2) (Jm q.2) - fderiv ℝ α q (0, Jm q.2) (Lm q.2)) +
        fderiv ℝ α q (1, 0) (Lm q.2) *
          (fderiv ℝ α q (0, Jm q.2) (Km q.2) - fderiv ℝ α q (0, Km q.2) (Jm q.2)) :=
    ((((cD_smooth hα hJ).mul ((cB_smooth hα hK hL).sub (cB_smooth hα hL hK))).add
      ((cD_smooth hα hK).mul ((cB_smooth hα hL hJ).sub (cB_smooth hα hJ hL)))).add
      ((cD_smooth hα hL).mul ((cB_smooth hα hJ hK).sub (cB_smooth hα hK hJ)))).continuous
  exact hnum.continuousAt.div (κ_smooth hα).continuous.continuousAt hq

end smooth

/-! ### Equivariance -/

lemma gin_neg (hα : Differentiable ℝ α) (hodd : ∀ t y, α (t, -y) = -α (t, y)) (t : ℝ) (y : Phase) :
    α (t, -y) = -α (t, y) ∧ fderiv ℝ α (t, -y) (1, 0) = -fderiv ℝ α (t, y) (1, 0) ∧
      ∀ u, fderiv ℝ α (t, -y) (0, u) = fderiv ℝ α (t, y) (0, u) := by
  set M : (ℝ × Phase) →L[ℝ] (ℝ × Phase) :=
    (ContinuousLinearMap.fst ℝ ℝ Phase).prod (-ContinuousLinearMap.snd ℝ ℝ Phase)
  have hM : ∀ p : ℝ × Phase, M p = (p.1, -p.2) := fun p => rfl
  have hfun : (α ∘ M) = fun p => -α p := funext fun p => by
    simp only [Function.comp_apply, hM]; exact hodd p.1 p.2
  have h1 : HasFDerivAt (α ∘ M) ((fderiv ℝ α (t, -y)).comp M) (t, y) :=
    (hα (t, -y)).hasFDerivAt.comp (t, y) M.hasFDerivAt
  rw [hfun] at h1
  have h2 := h1.unique (hα (t, y)).hasFDerivAt.neg
  refine ⟨hodd t y, ?_, fun u => ?_⟩
  · have := congrArg (fun L : (ℝ × Phase) →L[ℝ] (Phase →L[ℝ] ℝ) => L (1, 0)) h2
    simpa [hM] using this
  · have := congrArg (fun L : (ℝ × Phase) →L[ℝ] (Phase →L[ℝ] ℝ) => L (0, -u)) h2
    simp only [ContinuousLinearMap.comp_apply, hM, neg_neg, ContinuousLinearMap.neg_apply] at this
    have hlin : fderiv ℝ α (t, y) (0, -u) = -fderiv ℝ α (t, y) (0, u) := by
      rw [show ((0 : ℝ), -u) = -((0 : ℝ), u) by simp, map_neg]
    rw [this, hlin, neg_neg]

lemma ginX_neg (hα : Differentiable ℝ α) (hodd : ∀ t y, α (t, -y) = -α (t, y)) (t : ℝ)
    (z : Phase) : (gin α (t, -z)).X (-z) = -(gin α (t, z)).X z := by
  obtain ⟨h0, h1, h2⟩ := gin_neg hα hodd t z
  have hA : ∀ u : Phase → Phase, (∀ z, u (-z) = -u z) → α (t, -z) (u (-z)) = α (t, z) (u z) := by
    intro u hu; rw [h0, hu, ContinuousLinearMap.neg_apply, map_neg, neg_neg]
  have hD : ∀ u : Phase → Phase, (∀ z, u (-z) = -u z) →
      fderiv ℝ α (t, -z) (1, 0) (u (-z)) = fderiv ℝ α (t, z) (1, 0) (u z) := by
    intro u hu; rw [h1, hu, ContinuousLinearMap.neg_apply, map_neg, neg_neg]
  have hB : ∀ u v : Phase → Phase, (∀ z, u (-z) = -u z) → (∀ z, v (-z) = -v z) →
      fderiv ℝ α (t, -z) (0, u (-z)) (v (-z)) = fderiv ℝ α (t, z) (0, u z) (v z) := by
    intro u v hu hv
    rw [h2, hu, hv, map_neg]
    have e1 : ((0:ℝ), -u z) = -((0:ℝ), u z) := by simp
    rw [e1, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  have e := ginX_eq (α := α) (t, -z)
  have e' := ginX_eq (α := α) (t, z)
  simp only at e e'
  rw [e, e']
  simp only [hA Jm Jm_neg, hA Km Km_neg, hA Lm Lm_neg, hD Jm Jm_neg, hD Km Km_neg, hD Lm Lm_neg,
    hB Jm Km Jm_neg Km_neg, hB Km Jm Km_neg Jm_neg, hB Jm Lm Jm_neg Lm_neg,
    hB Lm Jm Lm_neg Jm_neg, hB Km Lm Km_neg Lm_neg, hB Lm Km Lm_neg Km_neg]
  simp only [Jm_neg, Km_neg, Lm_neg, smul_neg, neg_add]

lemma grayW_odd (hα : Differentiable ℝ α) (hodd : ∀ t y, α (t, -y) = -α (t, y)) (t : ℝ)
    (y : Phase) : grayW α t (-y) = -grayW α t y := by
  simp only [grayW, ν_neg]
  exact ginX_neg hα hodd t (ν y)

end

end SphereFlow

end

section
-- from Scratch/SF13.lean

/-!
# Gray stability on `S³` (Blueprint Lemma 2.2, global form): the theorem
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {α : ℝ × Phase → (Phase →L[ℝ] ℝ)}

lemma grayW_sphere {t : ℝ} {z : Phase} (hz : z ∈ unitThreeSphere) :
    grayW α t z = (gin α (t, z)).X z := by
  simp [grayW, ν_of_sphere hz]

end

end SphereFlow

end

section
-- from Scratch/SF14.lean

/-!
# Relative (cut-off) Gray stability on `S³`

The family `α` is only assumed contact on `S³ ∩ O`. The Gray field is cut off by an even
smooth function `ρ` with `tsupport ρ` inside the cone over `O`. Whenever the trajectory of
`y ∈ S³` stays in `{ρ = 1}` for `t ∈ [0,1]`, the Gray relation holds at `y`.

We also prove that a field vanishing on a compact set `C` fixes `C`, and that points close to `C`
stay close for `t ∈ [0,1]`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {α : ℝ × Phase → (Phase →L[ℝ] ℝ)}

/-- The cut-off Gray field. -/
def grayXρ (α : ℝ × Phase → (Phase →L[ℝ] ℝ)) (ρ : Phase → ℝ) : ℝ → Phase → Phase :=
  extend fun t y => ρ y • grayW α t y

structure LocalGrayData (α : ℝ × Phase → (Phase →L[ℝ] ℝ)) (ρ : Phase → ℝ) (O : Set Phase) :
    Prop where
  smooth : ContDiff ℝ ∞ α
  ρsmooth : ContDiff ℝ ∞ ρ
  contact : ∀ t, ∀ z ∈ unitThreeSphere, z ∈ O → (gin α (t, z)).κ z ≠ 0
  supp : ∀ y ∈ tsupport ρ, nrm y ≠ 0 → ν y ∈ O

variable {ρ : Phase → ℝ} {O : Set Phase}

lemma grayXρ_cfield (h : LocalGrayData α ρ O) : CField (grayXρ α ρ) 2 := by
  refine extend_cfield fun p hp => ?_
  have hn : nrm p.2 ≠ 0 := by have := hp.1; intro h0; rw [h0] at this; norm_num at this
  by_cases hs : p.2 ∈ tsupport ρ
  · have hO := h.supp _ hs hn
    have hW : ContDiffAt ℝ ∞ (G (grayW α)) p := by
      have hν : ContDiffAt ℝ ∞ (fun p : ℝ × Phase => (p.1, ν p.2)) p :=
        contDiffAt_fst.prodMk ((ν_contDiffAt hn).comp p contDiffAt_snd)
      exact (ginX_contDiffAt h.smooth (q := (p.1, ν p.2))
        (h.contact p.1 _ (ν_mem hn) hO)).comp p hν
    exact ((h.ρsmooth.comp contDiff_snd).contDiffAt).smul hW
  · have hev : ρ =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.1 hs
    have hev' : G (fun t y => ρ y • grayW α t y) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds hev] with q hq
      simp only [mem_preimage, Pi.zero_apply] at hq
      simp only [G]
      rw [show ρ q.2 = 0 from hq, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev'

lemma grayXρ_odd (h : LocalGrayData α ρ O) (hodd : ∀ t y, α (t, -y) = -α (t, y))
    (hρeven : ∀ y, ρ (-y) = ρ y) (t : ℝ) (y : Phase) :
    grayXρ α ρ t (-y) = -grayXρ α ρ t y :=
  extend_odd (fun t y => by
    rw [hρeven, grayW_odd (h.smooth.differentiable (by simp)) hodd, smul_neg]) t y

lemma grayXρ_sphere_eq {t : ℝ} {z : Phase} (hz : z ∈ unitThreeSphere) :
    grayXρ α ρ t z = ρ z • (gin α (t, z)).X z := by
  rw [grayXρ, extend_eq ((mem_sphere_iff z).1 hz), grayW_sphere hz]
  rw [grayW_sphere hz, phaseDot_smul_right, (gin α (t, z)).X_perp z, mul_zero]

/-- **Relative Gray stability.** -/
theorem gray_local (h : LocalGrayData α ρ O) {y : Phase} (hy : y ∈ unitThreeSphere)
    (hstay : ∀ t ∈ Icc (0:ℝ) 1, ρ (flowC (grayXρ α ρ) t y) = 1) :
    ∃ f : ℝ, 0 < f ∧ ∀ v : Phase, phaseDot y v = 0 →
      α (1, flowC (grayXρ α ρ) 1 y) (fderiv ℝ (flowC (grayXρ α ρ) 1) y v) =
        f * α (0, y) v := by
  set X := grayXρ α ρ
  have hX := grayXρ_cfield h
  have hT : ∀ t y, phaseDot y (X t y) = 0 := extend_perp
  have hα := h.smooth
  have hαd : Differentiable ℝ α := hα.differentiable (by simp)
  have hΦc : Continuous (Φf X) := (Φf_smooth hX).continuous
  have hΦS : ∀ t, Φf X (t, y) ∈ unitThreeSphere := fun t => by
    have hy' := hy
    rw [mem_sphere_iff] at hy' ⊢
    show nrm (flowC X t y) = 1
    rw [flowC_nrm hX hT, hy']
  -- contact along the trajectory
  have hκt : ∀ t ∈ Icc (0:ℝ) 1, (gin α (t, Φf X (t, y))).κ (Φf X (t, y)) ≠ 0 := by
    intro t ht
    have hz := hΦS t
    have hρ1 : ρ (Φf X (t, y)) = 1 := hstay t ht
    have hs : Φf X (t, y) ∈ tsupport ρ := subset_tsupport _ (by
      simp only [Function.mem_support, hρ1]; norm_num)
    have hzn : nrm (Φf X (t, y)) ≠ 0 := by rw [(mem_sphere_iff _).1 hz]; norm_num
    have := h.supp _ hs hzn
    rw [ν_of_sphere hz] at this
    exact h.contact t _ hz this
  set c : ℝ → ℝ := fun t => max 0 (min t 1)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcI : ∀ t, c t ∈ Icc (0:ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcid : ∀ t ∈ Icc (0:ℝ) 1, c t = t := fun t ht => by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  set μ' : ℝ → ℝ := fun t => grayμ α (c t, Φf X (c t, y))
  have hμ' : Continuous μ' := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hz := hΦS (c t)
    have hzn : nrm (Φf X (c t, y)) ≠ 0 := by rw [(mem_sphere_iff _).1 hz]; norm_num
    have h1 : ContinuousAt (fun q : ℝ × Phase => (gin α q).μ q.2) (c t, ν (Φf X (c t, y))) := by
      apply ginμ_continuousAt hα
      rw [ν_of_sphere hz]; exact hκt _ (hcI t)
    have hpath : Continuous fun s : ℝ => Φf X (c s, y) :=
      hΦc.comp (hc.prodMk continuous_const)
    have h2 : ContinuousAt (fun s : ℝ => (c s, ν (Φf X (c s, y)))) t :=
      hc.continuousAt.prodMk
        (ContinuousAt.comp (g := ν) (ν_contDiffAt hzn).continuousAt hpath.continuousAt)
    exact ContinuousAt.comp (g := fun q : ℝ × Phase => (gin α q).μ q.2) h1 h2
  refine ⟨Real.exp (∫ s in (0:ℝ)..1, μ' s), Real.exp_pos _, fun v hv => ?_⟩
  refine moser_core hX α (hα.of_le (by exact_mod_cast le_top)) μ' hμ' y v (fun t ht => ?_)
  set z := Φf X (t, y)
  set w := wf X y v t
  have hz : z ∈ unitThreeSphere := hΦS t
  have hzn : nrm z = 1 := (mem_sphere_iff z).1 hz
  have hw : phaseDot z w = 0 := by
    show phaseDot (flowC X t y) (fderiv ℝ (Φf X) (t, y) (0, v)) = 0
    rw [← Φf_partial_y hX, flowC_dot hX hT, hv]
  set g := gin α (t, z)
  have hgκ : g.κ z ≠ 0 := hκt t ht
  rw [Xc_eq_fun ht]
  have hXz : X t z = g.X z := by
    show grayXρ α ρ t z = g.X z
    rw [grayXρ_sphere_eq hz, show ρ z = 1 from hstay t ht, one_smul]
  have h1 : fderiv ℝ α (t, z) ((1 : ℝ), X t z) w = g.Ad w + g.B (g.X z) w := by
    rw [hXz, show ((1 : ℝ), g.X z) = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), g.X z) by simp, map_add,
      ContinuousLinearMap.add_apply]
    rfl
  have hXd : Differentiable ℝ (X t) := fun y' =>
    (hX.smooth.differentiable (by simp) (t, y')).comp y'
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hαt : ∀ z', HasFDerivAt (fun z' => α (t, z')) ((fderiv ℝ α (t, z')).comp
      (ContinuousLinearMap.inr ℝ ℝ Phase)) z' := fun z' =>
    (hαd (t, z')).hasFDerivAt.comp z' (hasFDerivAt_prodMk_right t z')
  have hh : HasFDerivAt (fun z' => α (t, z') (X t z'))
      ((α (t, z)).comp (fderiv ℝ (X t) z) +
        ((fderiv ℝ α (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)).flip (X t z)) z :=
    (hαt z).clm_apply (hXd z).hasFDerivAt
  -- `α(X)` vanishes on the whole sphere
  have hzero : fderiv ℝ (fun z' => α (t, z') (X t z')) z w =
      fderiv ℝ (fun _ : Phase => (0:ℝ)) z w :=
    fderiv_eq_of_eqOn hz hw hh.differentiableAt (differentiableAt_const _) fun z' hz' => by
      show α (t, z') (grayXρ α ρ t z') = 0
      rw [grayXρ_sphere_eq hz', map_smul, smul_eq_mul]
      by_cases hρ : ρ z' = 0
      · rw [hρ, zero_mul]
      · have hs : z' ∈ tsupport ρ := subset_tsupport _ (by simpa using hρ)
        have hzn' : nrm z' ≠ 0 := by rw [(mem_sphere_iff _).1 hz']; norm_num
        have hO := h.supp _ hs hzn'
        rw [ν_of_sphere hz'] at hO
        rw [show α (t, z') ((gin α (t, z')).X z') = 0 from
          (gin α (t, z')).A_X z' (h.contact t z' hz' hO), mul_zero]
  rw [hh.fderiv] at hzero
  have e1 : ((α (t, z)).comp (fderiv ℝ (X t) z) +
      ((fderiv ℝ α (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)).flip (X t z)) w =
      α (t, z) (fderiv ℝ (X t) z w) + g.B w (X t z) := rfl
  have e2 : fderiv ℝ (fun _ : Phase => (0:ℝ)) z w = 0 := by simp
  rw [e1, e2, hXz] at hzero
  have h2 : α (t, z) (fderiv ℝ (X t) z w) = -g.B w (g.X z) := by linarith
  rw [h1, h2]
  have hid := g.identity z hzn hgκ hw
  have hμz : μ' t = g.μ z := by
    show grayμ α (c t, Φf X (c t, y)) = g.μ z
    rw [hcid t ht]
    simp [grayμ, ν_of_sphere hz, g, z]
  rw [hμz]
  simp only [GrayIn.dα] at hid
  have hA : g.A w = α (t, z) w := rfl
  rw [← hA]
  linarith

/-! ### Fields vanishing on a compact set -/

variable {X : ℝ → Phase → Phase} {R : ℝ}

lemma flowC_fixed (hX : CField X R) {c : Phase} (hc : ∀ t, X t c = 0) (t : ℝ) :
    flowC X t c = c := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  have hd : ∀ s, HasDerivAt (fun _ : ℝ => c) (Xc X s c) s := fun s => by
    rw [show Xc X s c = X (clampF 0 1 s) c from rfl, hc]; exact hasDerivAt_const s c
  have := GlobalFlow.eq_flow (Xc_cont hX) hL hd t
  exact this.symm

/-- Points near a fixed compact set stay near it for `t ∈ [0,1]`. -/
lemma flowC_stay (hX : CField X R) {C U : Set Phase} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (hfix : ∀ t, ∀ c ∈ C, X t c = 0) :
    ∃ V : Set Phase, IsOpen V ∧ C ⊆ V ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ V, flowC X t y ∈ U := by
  have hcont : Continuous fun p : ℝ × Phase => flowC X p.1 p.2 := (flowC_joint hX).continuous
  have hn : IsOpen ((fun p : ℝ × Phase => flowC X p.1 p.2) ⁻¹' U) := hU.preimage hcont
  have hsub : Icc (0:ℝ) 1 ×ˢ C ⊆ (fun p : ℝ × Phase => flowC X p.1 p.2) ⁻¹' U := by
    rintro ⟨t, c⟩ ⟨_, hc⟩
    simp only [mem_preimage]
    rw [flowC_fixed hX (fun s => hfix s c hc) t]
    exact hCU hc
  obtain ⟨u, v, _, hv, hu1, hv1, huv⟩ := generalized_tube_lemma isCompact_Icc hC hn hsub
  refine ⟨v, hv, hv1, fun t ht y hy => ?_⟩
  have := huv (Set.mk_mem_prod (hu1 ht) hy)
  exact this

end

end SphereFlow

end

section
-- from Scratch/SF15.lean

/-!
# Embeddings near compact sets

* `injOn_nhds_of_compact`: a continuous map that is injective on a compact set and locally
  injective near it is injective on a neighbourhood.
* `embedding_near_compact`: a smooth self-map of a finite-dimensional space with invertible
  derivative along a compact set `C`, injective on `C`, restricts to a diffeomorphism from an open
  neighbourhood `U` of `C` onto the open set `F '' U`, with a smooth inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace Embed

section Topo

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

theorem injOn_nhds_of_compact {f : X → Y} (hf : Continuous f) {C : Set X} (hC : IsCompact C)
    (hinj : InjOn f C) (hloc : ∀ c ∈ C, ∃ U ∈ 𝓝 c, InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧ InjOn f U := by
  set W : Set (X × X) := {p | p.1 = p.2 ∨ f p.1 ≠ f p.2}
  have hW : W ∈ 𝓝ˢ (C ×ˢ C) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    by_cases hab : a = b
    · subst hab
      obtain ⟨U, hU, hUi⟩ := hloc a ha
      filter_upwards [prod_mem_nhds hU hU] with p hp
      by_cases h : f p.1 = f p.2
      · exact Or.inl (hUi hp.1 hp.2 h)
      · exact Or.inr h
    · have hne : f a ≠ f b := fun h => hab (hinj ha hb h)
      have ho : IsOpen {p : X × X | f p.1 ≠ f p.2} :=
        isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)
      filter_upwards [ho.mem_nhds hne] with p hp
      exact Or.inr hp
  rw [hC.nhdsSet_prod_eq hC] at hW
  obtain ⟨U, hU, hUW⟩ := Filter.mem_prod_self_iff.1 hW
  refine ⟨interior U, isOpen_interior, ?_, fun x hx y hy hxy => ?_⟩
  · exact subset_interior_iff_mem_nhdsSet.2 hU
  · have hmem : (x, y) ∈ U ×ˢ U := ⟨interior_subset hx, interior_subset hy⟩
    rcases hUW hmem with h | h
    · exact h
    · exact absurd hxy h

end Topo

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The set of points with invertible derivative is open. -/
lemma isOpen_invertible {F : E → E} (hF : ContDiff ℝ 1 F) :
    IsOpen {x | ∃ e : E ≃L[ℝ] E, fderiv ℝ F x = (e : E →L[ℝ] E)} := by
  have h1 : IsOpen (range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) := ContinuousLinearEquiv.isOpen
  have h2 := h1.preimage (hF.continuous_fderiv (by norm_num))
  convert h2 using 1
  ext x; simp [eq_comm]

theorem embedding_near_compact {F : E → E} (hF : ContDiff ℝ ∞ F) {C : Set E} (hC : IsCompact C)
    (hinj : InjOn F C) (hinv : ∀ c ∈ C, ∃ e : E ≃L[ℝ] E, fderiv ℝ F c = (e : E →L[ℝ] E)) :
    ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧ InjOn F U ∧ IsOpen (F '' U) ∧ ∃ g : E → E,
      (∀ x ∈ U, g (F x) = x) ∧ (∀ y ∈ F '' U, ContDiffAt ℝ ∞ g y) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
  set Wv := {x | ∃ e : E ≃L[ℝ] E, fderiv ℝ F x = (e : E →L[ℝ] E)}
  have hWv : IsOpen Wv := isOpen_invertible hF1
  have hdiff : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (hF.differentiable (by simp) x).hasFDerivAt
  -- local homeomorphisms at points of `Wv`
  have hloc : ∀ x ∈ Wv, ∃ e : E ≃L[ℝ] E, HasFDerivAt F (e : E →L[ℝ] E) x := by
    rintro x ⟨e, he⟩; exact ⟨e, he ▸ hdiff x⟩
  obtain ⟨U₀, hU₀, hCU₀, hU₀i⟩ := injOn_nhds_of_compact hF.continuous hC hinj (fun c hc => by
    obtain ⟨e, he⟩ := hloc c (hinv c hc)
    set P := hF.contDiffAt.toOpenPartialHomeomorph F he hn
    exact ⟨P.source, P.open_source.mem_nhds (hF.contDiffAt.mem_toOpenPartialHomeomorph_source he hn),
      P.injOn⟩)
  set U := U₀ ∩ Wv
  have hUo : IsOpen U := hU₀.inter hWv
  have hCU : C ⊆ U := fun c hc => ⟨hCU₀ hc, hinv c hc⟩
  have hUi : InjOn F U := hU₀i.mono inter_subset_left
  -- image neighbourhoods
  have himg : ∀ x ∈ U, ∃ e : E ≃L[ℝ] E, ∃ hf' : HasFDerivAt F (e : E →L[ℝ] E) x,
      F '' (U ∩ (hF.contDiffAt.toOpenPartialHomeomorph F hf' hn).source) ∈ 𝓝 (F x) := by
    intro x hx
    obtain ⟨e, he⟩ := hloc x hx.2
    refine ⟨e, he, ?_⟩
    set P := hF.contDiffAt.toOpenPartialHomeomorph F he hn
    have hxs : x ∈ P.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source he hn
    have hopen : IsOpen (P '' (U ∩ P.source)) :=
      P.isOpen_image_of_subset_source (hUo.inter P.open_source) inter_subset_right
    exact hopen.mem_nhds ⟨x, ⟨hx, hxs⟩, rfl⟩
  have hFUo : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hmem⟩ := himg x hx
    exact mem_of_superset hmem (image_mono inter_subset_left)
  classical
  set g : E → E := fun y => if h : ∃ x ∈ U, F x = y then h.choose else 0
  have hg : ∀ x ∈ U, g (F x) = x := by
    intro x hx
    have h : ∃ x' ∈ U, F x' = F x := ⟨x, hx, rfl⟩
    simp only [g, dif_pos h]
    exact hUi h.choose_spec.1 hx h.choose_spec.2
  refine ⟨U, hUo, hCU, hUi, hFUo, g, hg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hmem⟩ := himg x hx
  set P := hF.contDiffAt.toOpenPartialHomeomorph F he hn
  have hsmooth := hF.contDiffAt.to_localInverse he hn
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with y hy
  obtain ⟨x', ⟨hx'U, hx's⟩, rfl⟩ := hy
  rw [hg x' hx'U]
  show x' = P.symm (P x')
  rw [P.left_inv hx's]

end Diff

end Embed

end

section
-- from Scratch/SF16.lean

/-!
# The contact quantity `κ` for pulled-back forms

* `Tz z a b c = λ_z(a) dλ(b,c) + λ_z(b) dλ(c,a) + λ_z(c) dλ(a,b)`, with `dλ(b,c) = λ_b(c) - λ_c(b)`,
  is the value of `λ ∧ dλ` at `z`. It is trilinear and alternating.
* For a time-independent family `α(t, y) = Ψ^*λ (y)` with `Ψ` of class `C²`, the Gray quantity is
  `κ(y) = Tz (Ψ y) (DΨ e₁) (DΨ e₂) (DΨ e₃)` (frame `e = (J y, K y, L y)`).
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- `dλ`. -/
def dl (b c : Phase) : ℝ := phaseRadialContact b c - phaseRadialContact c b

/-- `λ ∧ dλ` at `z`. -/
def Tz (z a b c : Phase) : ℝ :=
  phaseRadialContact z a * dl b c + phaseRadialContact z b * dl c a +
    phaseRadialContact z c * dl a b

/-- The value on the standard frame: `κ(λ) = 1/2` on `S³`. -/
lemma Tz_frame {z : Phase} (hz : nrm z = 1) : Tz z (Jm z) (Km z) (Lm z) = 1 / 2 := by
  obtain ⟨j0, j1, j2, j3⟩ := Jm_apply z
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply z
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply z
  simp only [nrm, phaseDot] at hz
  simp only [Tz, dl, phaseRadialContact, phaseSymplecticForm, j0, j1, j2, j3, k0, k1, k2, k3,
    l0, l1, l2, l3]
  have : (z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3) ^ 2 = 1 := by rw [hz]; norm_num
  nlinarith [this]

/-! ### Pullbacks -/

variable {Ψ : Phase → Phase}

/-- The pulled-back form `Ψ^*λ`. -/
def pullL (Ψ : Phase → Phase) (y : Phase) : Phase →L[ℝ] ℝ := (lamL (Ψ y)).comp (fderiv ℝ Ψ y)

lemma pullL_apply (y v : Phase) : pullL Ψ y v = phaseRadialContact (Ψ y) (fderiv ℝ Ψ y v) := rfl

/-- The derivative of the pulled-back form, evaluated. -/
lemma pullL_deriv_apply {y : Phase} (hΨ : ContDiffAt ℝ 2 Ψ y) (u v : Phase) :
    fderiv ℝ (pullL Ψ) y u v =
      phaseRadialContact (fderiv ℝ Ψ y u) (fderiv ℝ Ψ y v) +
        phaseRadialContact (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y u v) := by
  have hd1 : HasFDerivAt Ψ (fderiv ℝ Ψ y) y :=
    (hΨ.differentiableAt (by norm_num)).hasFDerivAt
  have hD : DifferentiableAt ℝ (fderiv ℝ Ψ) y := by
    have := hΨ.fderiv_right (m := 1) (by norm_num)
    exact this.differentiableAt one_ne_zero
  have hlam : HasFDerivAt (fun y => lamL (Ψ y)) (lamL.comp (fderiv ℝ Ψ y)) y :=
    lamL.hasFDerivAt.comp y hd1
  have h := hlam.clm_comp hD.hasFDerivAt
  rw [show pullL Ψ = fun y => (lamL (Ψ y)).comp (fderiv ℝ Ψ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, lamL_apply]
  ring

/-- `d(Ψ^*λ) = Ψ^*dλ`. -/
lemma pullL_d {y : Phase} (hΨ : ContDiffAt ℝ 2 Ψ y) (u v : Phase) :
    fderiv ℝ (pullL Ψ) y u v - fderiv ℝ (pullL Ψ) y v u =
      dl (fderiv ℝ Ψ y u) (fderiv ℝ Ψ y v) := by
  rw [pullL_deriv_apply hΨ, pullL_deriv_apply hΨ]
  have hsym : IsSymmSndFDerivAt ℝ Ψ y := hΨ.isSymmSndFDerivAt (by simp)
  rw [hsym.eq u v]
  simp only [dl]; ring

/-- The time-independent family of a pulled-back form. -/
def pullFam (Ψ : Phase → Phase) (p : ℝ × Phase) : Phase →L[ℝ] ℝ := pullL Ψ p.2

/-- `κ` of a pulled-back form. -/
theorem kappa_pull {y : Phase} (hΨ : ContDiffAt ℝ 2 Ψ y) (t : ℝ) :
    (gin (pullFam Ψ) (t, y)).κ y =
      Tz (Ψ y) (fderiv ℝ Ψ y (Jm y)) (fderiv ℝ Ψ y (Km y)) (fderiv ℝ Ψ y (Lm y)) := by
  have hd : HasFDerivAt (pullL Ψ) (fderiv ℝ (pullL Ψ) y) y := by
    have hD : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
      (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1 : HasFDerivAt Ψ (fderiv ℝ Ψ y) y :=
      (hΨ.differentiableAt (by norm_num)).hasFDerivAt
    exact ((lamL.hasFDerivAt.comp y hd1).clm_comp hD.hasFDerivAt).differentiableAt.hasFDerivAt
  have hfam : HasFDerivAt (pullFam Ψ) ((fderiv ℝ (pullL Ψ) y).comp
      (ContinuousLinearMap.snd ℝ ℝ Phase)) (t, y) :=
    hd.comp (t, y) hasFDerivAt_snd
  have hB : ∀ u v, fderiv ℝ (pullFam Ψ) (t, y) (0, u) v = fderiv ℝ (pullL Ψ) y u v := by
    intro u v; rw [hfam.fderiv]; rfl
  simp only [GrayIn.κ, GrayIn.a1, GrayIn.a2, GrayIn.a3, GrayIn.o1, GrayIn.o2, GrayIn.o3,
    GrayIn.dα, gin]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hB]
  rw [pullL_d hΨ, pullL_d hΨ, pullL_d hΨ]
  simp only [pullFam, pullL_apply, Tz]

end

end SphereFlow

end

section
-- from Scratch/SF17.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 1)

A parametrized knot `γ : Plane → Phase` (on the unit circle) gets the tubular map

  `Tm γ q = |p| · ν(γ̂(p) + q₂ K γ̂(p) + q₃ L γ̂(p))`,  `p = (q₀, q₁)`, `γ̂(p) = γ(p/|p|)`,

whose normal frame `(K γ, L γ)` spans the contact plane `ξ` along `γ`. We prove smoothness off
`p = 0`, the norm identity `|Tm γ q|² = |p|²`, antipodal symmetry, and introduce the globally
smooth cut-off version `Tc`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- A parametrized, antipodally symmetric, positively transverse knot on `S³`. -/
structure TKnot (γ : Plane → Phase) : Prop where
  smooth : ∀ u ∈ unitCircle, ContDiffAt ℝ ∞ γ u
  sphere : ∀ u ∈ unitCircle, γ u ∈ unitThreeSphere
  inj : Set.InjOn γ unitCircle
  odd : ∀ u ∈ unitCircle, γ (-u) = -γ u
  pos : ∀ u ∈ unitCircle, 0 < phaseRadialContact (γ u) (fderiv ℝ γ u (circleTangent u))

/-- The planar part of a parameter. -/
def pP (q : Phase) : Plane := ![q 0, q 1]
def rr (q : Phase) : ℝ := Real.sqrt (planeNormSq (pP q))
def uu (q : Phase) : Plane := (rr q)⁻¹ • pP q
def gh (γ : Plane → Phase) (q : Phase) : Phase := γ (uu q)

/-- The tubular map. -/
def Tm (γ : Plane → Phase) (q : Phase) : Phase :=
  rr q • ν (gh γ q + q 2 • Km (gh γ q) + q 3 • Lm (gh γ q))

/-- Parameter of a knot point. -/
def qOf (u : Plane) : Phase := ![u 0, u 1, 0, 0]

/-- The antipodal symmetry of the parameter space. -/
def σq (q : Phase) : Phase := ![-q 0, -q 1, q 2, q 3]

variable {γ : Plane → Phase}

/-! ### The globally smooth cut-off -/

/-- Cut-off: `1` for `|p|² ∈ [3/4, 5/4]`, `0` for `|p|² ≤ 1/2` or `≥ 3/2`. -/
def χc (s : ℝ) : ℝ := bump 3 5 (4 * s)

lemma χc_contDiff : ContDiff ℝ ∞ χc := (bump_contDiff 3 5).comp (contDiff_const.mul contDiff_id)

lemma χc_one {s : ℝ} (h : s ∈ Icc (3/4 : ℝ) (5/4)) : χc s = 1 :=
  bump_eq_one ⟨by linarith [h.1], by linarith [h.2]⟩

lemma χc_low {s : ℝ} (h : s ≤ 1 / 2) : χc s = 0 := bump_eq_zero_of_le (by linarith)

end

end SphereFlow

end

section
-- from Scratch/SF18.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 2): derivatives along the knot

At `qOf u` the derivative of `Tm γ` sends

* `qOf u ↦ γ u`, `qOf (circleTangent u) ↦ γ'(u)`, `e₂ ↦ K γ u`, `e₃ ↦ L γ u`,

and is invertible (positive transversality). Hence `Tc γ` is a diffeomorphism from a neighbourhood
of the core circle onto a neighbourhood of the knot.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {γ : Plane → Phase}

/-- Derivative of `ν` along a tangent line at a sphere point. -/
lemma ν_line {y v : Phase} (hy : nrm y = 1) (hv : phaseDot y v = 0) :
    HasDerivAt (fun s : ℝ => ν (y + s • v)) v 0 := by
  set n : ℝ → ℝ := fun s => nrm (y + s • v)
  have hn : ∀ s, n s = 1 + s ^ 2 * nrm v := fun s => by
    simp only [n]; rw [nrm_add_smul y v s hv, hy]
  have hnpos : ∀ s, 0 < n s := fun s => by
    rw [hn]; nlinarith [nrm_nonneg v, sq_nonneg s]
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have hnd : HasDerivAt n 0 0 := by
    have := nrm_hasDerivAt_comp hl
    simpa [hv] using this
  have hsq := hnd.sqrt (hnpos 0).ne'
  have hinv := hsq.inv (Real.sqrt_pos.2 (hnpos 0)).ne'
  have key := hinv.smul hl
  simp only [zero_div, neg_zero] at key
  have hg0 : (Real.sqrt (n 0))⁻¹ = 1 := by simp [n, hy]
  have e : (fun y => √(n y))⁻¹ 0 • v + (0:ℝ) • (y + (0:ℝ) • v) = v := by
    simp only [Pi.inv_apply, hg0]; simp
  rw [e] at key
  exact key

/-- Directional derivatives via lines. -/
lemma fderiv_line {f : Phase → Phase} {x d v : Phase} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun s : ℝ => f (x + s • d)) v 0) : fderiv ℝ f x d = v := by
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  exact this.unique h

/-- The tangent vector of the knot. -/
def γd (γ : Plane → Phase) (u : Plane) : Phase := fderiv ℝ γ u (circleTangent u)

end

end SphereFlow

end

section
-- from Scratch/SF19.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 3): the tubular neighbourhood

The derivative of `Tm γ` along the core circle is invertible, so `Tm γ` restricts to a
diffeomorphism from an open, `σq`-invariant neighbourhood `U` of the core circle (inside the shell
`|p|² ∈ (3/4, 5/4)`) onto an open neighbourhood of the knot, with a smooth inverse.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {γ : Plane → Phase}

/-- Inner products of the quaternion frame. -/
lemma frame_dots (z : Phase) :
    phaseDot (Jm z) z = 0 ∧ phaseDot (Jm z) (Km z) = 0 ∧ phaseDot (Jm z) (Lm z) = 0 ∧
    phaseDot (Km z) z = 0 ∧ phaseDot (Km z) (Km z) = nrm z ∧ phaseDot (Km z) (Lm z) = 0 ∧
    phaseDot (Lm z) z = 0 ∧ phaseDot (Lm z) (Lm z) = nrm z ∧ phaseDot (Lm z) (Km z) = 0 := by
  obtain ⟨j0, j1, j2, j3⟩ := Jm_apply z
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply z
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [nrm, phaseDot, j0, j1, j2, j3, k0, k1, k2, k3, l0, l1, l2, l3] <;> ring

/-! ### Compactness of the core -/

/-! ### The tubular neighbourhood -/

end

end SphereFlow

end

section
-- from Scratch/SF20.lean

/-!
# Blueprint Lemma 2.1, part 4: the comparison map `Ψ₀ = Tm γ₂ ∘ (Tm γ₁)⁻¹`

On the tubular neighbourhood `W₁` of `K₁ = γ₁(S¹)`:
* `Ψ₀` is smooth, odd, preserves `|y|`, and maps `γ₁ u ↦ γ₂ u`;
* `DΨ₀` sends `(γ₁, γ₁', Kγ₁, Lγ₁)` to `(γ₂, γ₂', Kγ₂, Lγ₂)` along the knot;
* `Ψ₀^*λ = h(u) · λ` at `γ₁ u` as full ambient covectors (`h > 0`);
* `κ(Ψ₀^*λ) > 0` at `γ₁ u`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- A tube around a knot. -/
structure Tube (γ : Plane → Phase) where
  U : Set Phase
  g : Phase → Phase
  isOpen : IsOpen U
  core : qOf '' unitCircle ⊆ U
  shell : ∀ q ∈ U, planeNormSq (pP q) ∈ Ioo (3/4 : ℝ) (5/4)
  symm : ∀ q ∈ U, σq q ∈ U
  inj : InjOn (Tm γ) U
  openImg : IsOpen (Tm γ '' U)
  left : ∀ q ∈ U, g (Tm γ q) = q
  smooth : ∀ y ∈ Tm γ '' U, ContDiffAt ℝ ∞ g y

variable {γ₁ γ₂ : Plane → Phase} (hγ₁ : TKnot γ₁) (hγ₂ : TKnot γ₂) (T : Tube γ₁)

/-- Its domain. -/
def Tube.W (T : Tube γ₁) : Set Phase := Tm γ₁ '' T.U

/-! ### `λ` along the frame -/

lemma lam_self (z : Phase) : phaseRadialContact z z = 0 := by
  rw [lam_eq, (frame_dots z).1]; ring

/-- The ratio of the knots' `λ`-speeds. -/
def hk (γ₁ γ₂ : Plane → Phase) (u : Plane) : ℝ :=
  phaseRadialContact (γ₂ u) (γd γ₂ u) / phaseRadialContact (γ₁ u) (γd γ₁ u)

end

end SphereFlow

end

section
-- from Scratch/SF21.lean

/-!
# Smooth cut-offs on `Phase`, and the scaling function of Lemma 2.1

* `exists_cutoff`: for compact `K ⊆ O` open there is a smooth `ρ : Phase → [0,1]` equal to `1` on
  an open neighbourhood of `K`, with `tsupport ρ ⊆ O`; it can be taken even when `K`, `O` are
  symmetric.
* Oddness of knot tangents: `γd γ (-u) = -γd γ u`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

local notation "sT" => Real.smoothTransition

theorem exists_cutoff {K O : Set Phase} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ρ : Phase → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ y, ρ y ∈ Icc (0:ℝ) 1) ∧
      (∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, ρ y = 1) ∧ tsupport ρ ⊆ O := by
  obtain ⟨O', hO', hKO', hclO', -⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨f, hfs, hf, hfr⟩ := hO'.exists_contDiff_support_eq (n := ⊤)
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨fun _ => 0, contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      ⟨∅, isOpen_empty, by simp [hKe], by simp⟩, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKn hf.continuous.continuousOn
  set m := f x₀
  have hpos : ∀ x ∈ K, 0 < f x := fun x hx => by
    have : x ∈ f.support := by rw [hfs]; exact hKO' hx
    have h0 := (hfr ⟨x, rfl⟩).1
    exact lt_of_le_of_ne h0 (Ne.symm this)
  have hm : 0 < m := hpos x₀ hx₀
  set ρ : Phase → ℝ := fun y => sT (4 * f y / m - 1)
  refine ⟨ρ, ?_, fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul hf).div_const m).sub contDiff_const)
  · refine ⟨{y | m / 2 < f y}, isOpen_lt continuous_const hf.continuous, fun x hx => ?_,
      fun y hy => ?_⟩
    · have := hmin hx; simp only [mem_setOf_eq] at this ⊢; linarith
    · apply Real.smoothTransition.one_of_one_le
      simp only [mem_setOf_eq] at hy
      rw [le_sub_iff_add_le, le_div_iff₀ hm]; linarith
  · refine (closure_mono ?_).trans hclO'
    intro y hy
    rw [← hfs]
    intro hf0
    apply hy
    simp only [ρ, hf0, mul_zero, zero_div, zero_sub]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)

theorem exists_cutoff_even {K O : Set Phase} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hKs : ∀ y ∈ K, -y ∈ K) (hOs : ∀ y ∈ O, -y ∈ O) :
    ∃ ρ : Phase → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ y, ρ y ∈ Icc (0:ℝ) 1) ∧ (∀ y, ρ (-y) = ρ y) ∧
      (∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, ρ y = 1) ∧ tsupport ρ ⊆ O := by
  obtain ⟨ρ, hρ, hr, ⟨V, hV, hKV, hV1⟩, hts⟩ := exists_cutoff hK hO hKO
  refine ⟨fun y => (ρ y + ρ (-y)) / 2, ?_, fun y => ?_, fun y => by simp [add_comm], ?_, ?_⟩
  · exact ((hρ.add (hρ.comp contDiff_neg)).div_const 2)
  · have h1 := hr y; have h2 := hr (-y)
    constructor <;> [linarith [h1.1, h2.1]; linarith [h1.2, h2.2]]
  · refine ⟨V ∩ Neg.neg ⁻¹' V, hV.inter (hV.preimage continuous_neg), fun x hx =>
      ⟨hKV hx, hKV (hKs x hx)⟩, fun y hy => ?_⟩
    show (ρ y + ρ (-y)) / 2 = 1
    rw [hV1 y hy.1, hV1 (-y) hy.2]; norm_num
  · have hsub : Function.support (fun y => (ρ y + ρ (-y)) / 2) ⊆
        tsupport ρ ∪ Neg.neg ⁻¹' tsupport ρ := by
      intro y hy
      by_contra h
      simp only [mem_union, mem_preimage, not_or] at h
      apply hy
      have h1 : ρ y = 0 := image_eq_zero_of_notMem_tsupport h.1
      have h2 : ρ (-y) = 0 := image_eq_zero_of_notMem_tsupport h.2
      simp [h1, h2]
    have hcl : IsClosed (tsupport ρ ∪ Neg.neg ⁻¹' tsupport ρ) :=
      (isClosed_tsupport ρ).union ((isClosed_tsupport ρ).preimage continuous_neg)
    refine (closure_minimal hsub hcl).trans ?_
    rintro y (hy | hy)
    · exact hts hy
    · have := hOs _ (hts hy); simpa using this

/-! ### Knot tangents of odd knots -/

variable {γ : Plane → Phase}

end

end SphereFlow

end

section
-- from Scratch/SF22.lean

/-!
# `κ` for scaled forms and convex combinations; cut-off products

* `kappa_comb`: `κ` is affine in the derivative `B` when the value `A` is fixed.
* `kappa_scaled`: for `β = H • λ`, `κ = H² · Tz(z, Jz, Kz, Lz)` (`= H²/2` on `S³`).
* `cutoff_smul_contDiff`: `ρ • F` is smooth if `F` is smooth on an open set containing `tsupport ρ`.
* `GrayIn.X_eq_zero_of_Ad`: the Gray vector vanishes when `Ad = 0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- The Gray vector vanishes when the form is stationary. -/
lemma GrayIn.X_eq_zero_of_Ad (g : GrayIn) (y : Phase) (h : g.Ad = 0) : g.X y = 0 := by
  simp [GrayIn.X, GrayIn.x1, GrayIn.x2, GrayIn.x3, GrayIn.d1, GrayIn.d2, GrayIn.d3, h]

/-- `κ` is affine in `B` for fixed `A`. -/
lemma kappa_comb (A Ad Ad₀ Ad₁ : Phase →L[ℝ] ℝ) (B₀ B₁ : Phase →L[ℝ] Phase →L[ℝ] ℝ) (s : ℝ)
    (y : Phase) :
    (GrayIn.mk A Ad ((1 - s) • B₀ + s • B₁)).κ y =
      (1 - s) * (GrayIn.mk A Ad₀ B₀).κ y + s * (GrayIn.mk A Ad₁ B₁).κ y := by
  simp only [GrayIn.κ, GrayIn.a1, GrayIn.a2, GrayIn.a3, GrayIn.o1, GrayIn.o2, GrayIn.o3,
    GrayIn.dα, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

variable {β : Phase → (Phase →L[ℝ] ℝ)}

/-- `κ` of a time-independent family. -/
lemma gin_static {y : Phase} (hβ : DifferentiableAt ℝ β y) (t : ℝ) :
    gin (fun p : ℝ × Phase => β p.2) (t, y) =
      ⟨β y, 0, fderiv ℝ β y⟩ := by
  have hd : HasFDerivAt (fun p : ℝ × Phase => β p.2) ((fderiv ℝ β y).comp
      (ContinuousLinearMap.snd ℝ ℝ Phase)) (t, y) :=
    hβ.hasFDerivAt.comp (t, y) hasFDerivAt_snd
  simp only [gin, hd.fderiv]
  congr 1
  ext v; simp

/-- `κ` of `H • λ`. -/
lemma kappa_scaled {H : Phase → ℝ} {z : Phase} (hH : DifferentiableAt ℝ H z) :
    (GrayIn.mk (H z • lamL z) 0 (fderiv ℝ (fun y => H y • lamL y) z)).κ z =
      H z ^ 2 * Tz z (Jm z) (Km z) (Lm z) := by
  have hd : HasFDerivAt (fun y => H y • lamL y)
      (H z • lamL + (fderiv ℝ H z).smulRight (lamL z)) z :=
    hH.hasFDerivAt.smul lamL.hasFDerivAt |>.congr_fderiv (by ext u v; simp [add_comm])
  rw [hd.fderiv]
  simp only [GrayIn.κ, GrayIn.a1, GrayIn.a2, GrayIn.a3, GrayIn.o1, GrayIn.o2, GrayIn.o3,
    GrayIn.dα, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, lamL_apply, Tz, dl]
  ring

/-- Cut-off products are smooth. -/
lemma cutoff_smul_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Phase → ℝ} {F : Phase → E} {W : Set Phase} (hW : IsOpen W) (hρ : ContDiff ℝ ∞ ρ)
    (hts : tsupport ρ ⊆ W) (hF : ∀ y ∈ W, ContDiffAt ℝ ∞ F y) :
    ContDiff ℝ ∞ (fun y => ρ y • F y) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ W
  · exact hρ.contDiffAt.smul (hF y hy)
  · have hev : ρ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hts h))
    have : (fun y => ρ y • F y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hev] with z hz; simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

lemma infty_add_one : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [← ENat.coe_top_add_one]; exact le_rfl

/-- Smoothness on an open set gives smoothness of the derivative there. -/
lemma fderiv_contDiffAt_of_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {W : Set E} (hW : IsOpen W)
    (hf : ∀ y ∈ W, ContDiffAt ℝ ∞ f y) {y : E} (hy : y ∈ W) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) y := by
  have hon : ContDiffOn ℝ ∞ f W := fun x hx => (hf x hx).contDiffWithinAt
  exact (hon.fderiv_of_isOpen hW infty_add_one).contDiffAt (hW.mem_nhds hy)

end

end SphereFlow

end

section
-- from Scratch/SF23.lean

/-!
# Blueprint Lemma 2.1: equivariant transverse knot neighbourhoods (contact germs)

For two antipodally symmetric, positively transverse knots `γ₁`, `γ₂` there is a map `Ψ`, smooth,
odd and contact (`Ψ^*λ = a λ`, `a > 0`) at sphere points of a symmetric neighbourhood of
`K₁ = γ₁(S¹)`, with `Ψ ∘ γ₁ = γ₂` on the circle.

Proof: `Ψ = Ψ₀ ∘ φ₁` with `Ψ₀ = Tm γ₂ ∘ (Tm γ₁)⁻¹` (which satisfies `Ψ₀^*λ = h λ` along `K₁`) and
`φ₁` the relative Gray isotopy for `α_t = (1-s(t)) hλ + s(t) Ψ₀^*λ`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

local notation "sT" => Real.smoothTransition

variable {γ₁ γ₂ : Plane → Phase}

/-! ### The scaling function -/

/-- The scaling function on the tube. -/
def Hk (γ₂ : Plane → Phase) (T : Tube γ₁) (y : Phase) : ℝ := hk γ₁ γ₂ (uu (T.g y))

end

end SphereFlow

end

section
-- from Scratch/SF24.lean

/-!
# Blueprint Lemma 2.1, part 5: the Gray family

With a cut-off `ρ` (`= 1` near `K₁`, supported in the tube), put

* `β₀ = (ρ Hk + 1 - ρ) λ`, `β₁ = ρ Ψ₀^*λ + (1 - ρ) β₀`,
* `α(t, y) = (1 - s(t)) β₀ + s(t) β₁` with `s` the smooth step.

Then `α` is smooth and odd, `β₀ = β₁` along `K₁`, and `κ(α_t) > 0` along `K₁` for every `t`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

local notation "sT" => Real.smoothTransition

variable {γ₁ γ₂ : Plane → Phase}

/-- Cut-off data for Lemma 2.1. -/
structure CutA (γ₂ : Plane → Phase) (T : Tube γ₁) where
  ρ : Phase → ℝ
  smooth : ContDiff ℝ ∞ ρ
  even : ∀ y, ρ (-y) = ρ y
  tsupp : tsupport ρ ⊆ T.W
  V : Set Phase
  isOpen : IsOpen V
  knot : γ₁ '' unitCircle ⊆ V
  one : ∀ y ∈ V, ρ y = 1
  Vsub : V ⊆ T.W ∩ {y | 0 < Hk γ₂ T y}

variable {T : Tube γ₁} (C : CutA γ₂ T)

variable (hγ₁ : TKnot γ₁) (hγ₂ : TKnot γ₂)

/-! ### Local forms near the knot -/

/-- The partial derivative as a CLM. -/
lemma partial_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Phase → F}
    (hf : Differentiable ℝ f) (t : ℝ) (z : Phase) :
    (fderiv ℝ f (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) =
      fderiv ℝ (fun y => f (t, y)) z := by
  have h := (hf (t, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
  rw [show (f ∘ fun y => (t, y)) = fun y => f (t, y) from rfl] at h
  rw [h.fderiv]

end

end SphereFlow

end

section
-- from Scratch/SF25.lean

/-!
# Blueprint Lemma 2.1: assembly
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

local notation "sT" => Real.smoothTransition

variable {γ₁ γ₂ : Plane → Phase} (hγ₁ : TKnot γ₁) (hγ₂ : TKnot γ₂) {T : Tube γ₁} (C : CutA γ₂ T)

/-- Clamp to `[0,1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma sT_clamp (t : ℝ) : sT (clamp01 t) = sT t := by
  rcases le_total t 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h, Real.smoothTransition.zero_of_nonpos]
    simp [clamp01, min_eq_left (h.trans zero_le_one), max_eq_left h]
  rcases le_total t 1 with h' | h'
  · simp [clamp01, min_eq_left h', max_eq_right h]
  · rw [Real.smoothTransition.one_of_one_le h', Real.smoothTransition.one_of_one_le]
    simp [clamp01, min_eq_right h']

end

end SphereFlow

end

section
-- from Scratch/SG1.lean

/-!
# Blueprint Lemma 2.3, part 1: `λ ∧ dλ` is a determinant

`Tz z a b c = -(1/2) det[z, a, b, c]` as a polynomial identity. Consequently, for a map `Ψ` with
`Ψ z = DΨ(z) z` (radially homogeneous) the Gray quantity of `Ψ^*λ` is `det DΨ(z) · κ(λ)(z)`; in
particular it is positive at sphere points iff `det DΨ(z) > 0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

lemma Tz_eq_det (z a b c : Phase) : Tz z a b c = -(1/2) * det4 z a b c := by
  simp only [Tz, dl, phaseRadialContact, phaseSymplecticForm, det4]; ring

lemma basis_expand (v : Phase) :
    v = v 0 • (Pi.single 0 1 : Phase) + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 +
      v 3 • Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Multiplicativity: `det [M a, M b, M c, M d] = det M · det [a, b, c, d]`. -/
lemma det4_map (M : Phase →L[ℝ] Phase) (a b c d : Phase) :
    det4 (M a) (M b) (M c) (M d) = detL M * det4 a b c d := by
  have ha := congrArg M (basis_expand a)
  have hb := congrArg M (basis_expand b)
  have hc := congrArg M (basis_expand c)
  have hd := congrArg M (basis_expand d)
  simp only [map_add, map_smul] at ha hb hc hd
  rw [ha, hb, hc, hd]
  simp only [detL, det4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `κ(Ψ^*λ) = det DΨ · κ(λ)` for maps with `DΨ(z) z = Ψ z`. -/
lemma kappa_pull_det {Ψ : Phase → Phase} {y : Phase} (hΨ : ContDiffAt ℝ 2 Ψ y)
    (hhom : fderiv ℝ Ψ y y = Ψ y) (t : ℝ) :
    (gin (pullFam Ψ) (t, y)).κ y = detL (fderiv ℝ Ψ y) * Tz y (Jm y) (Km y) (Lm y) := by
  rw [kappa_pull hΨ, Tz_eq_det, Tz_eq_det, ← hhom, det4_map]; ring

end

end SphereFlow

end

section
-- from Scratch/SG2.lean

/-!
# The relative germ theorem (generic Gray correction along a compact core)

Let `K ⊆ S³` be compact and antipodally symmetric, and let `Ψ₀` be smooth, odd and
`|·|`-preserving on a symmetric open `W ⊇ K`, with `Ψ₀^*λ = H λ` at points of `K` (as ambient
covectors, `H > 0`, `H` smooth and even on `W`) and `κ(Ψ₀^*λ) > 0` on `K`. Then there is a map
`Ψ = Ψ₀ ∘ φ₁`, equal to `Ψ₀` on `K`, which at sphere points of a symmetric neighbourhood of `K` is
smooth, odd, sphere-preserving and contact.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

local notation "sT" => Real.smoothTransition

structure GermData where
  K : Set Phase
  W : Set Phase
  Ψ0 : Phase → Phase
  H : Phase → ℝ
  Kcpt : IsCompact K
  Ksymm : ∀ y ∈ K, -y ∈ K
  Ksph : K ⊆ unitThreeSphere
  Wopen : IsOpen W
  KW : K ⊆ W
  Wsymm : ∀ y ∈ W, -y ∈ W
  Ψsmooth : ∀ y ∈ W, ContDiffAt ℝ ∞ Ψ0 y
  Ψodd : ∀ y ∈ W, Ψ0 (-y) = -Ψ0 y
  Ψnrm : ∀ y ∈ W, nrm (Ψ0 y) = nrm y
  Hsmooth : ∀ y ∈ W, ContDiffAt ℝ ∞ H y
  Heven : ∀ y ∈ W, H (-y) = H y
  Hpos : ∀ y ∈ K, 0 < H y
  match' : ∀ y ∈ K, pullL Ψ0 y = H y • lamL y
  kappa : ∀ y ∈ K, ∀ t, 0 < (gin (pullFam Ψ0) (t, y)).κ y

namespace GermData

variable (G : GermData)

/-- Cut-off data. -/
structure Cut where
  ρ : Phase → ℝ
  smooth : ContDiff ℝ ∞ ρ
  even : ∀ y, ρ (-y) = ρ y
  tsupp : tsupport ρ ⊆ G.W
  V : Set Phase
  isOpen : IsOpen V
  core : G.K ⊆ V
  one : ∀ y ∈ V, ρ y = 1
  Vsub : V ⊆ G.W ∩ {y | 0 < G.H y}

lemma Cut.exists' : Nonempty G.Cut := by
  set Ga := G.W ∩ G.H ⁻¹' Ioi 0
  have hHc : ContinuousOn G.H G.W := fun y hy => (G.Hsmooth y hy).continuousAt.continuousWithinAt
  have hGa : IsOpen Ga := hHc.isOpen_inter_preimage G.Wopen isOpen_Ioi
  have hKGa : G.K ⊆ Ga := fun y hy => ⟨G.KW hy, G.Hpos y hy⟩
  have hGas : ∀ y ∈ Ga, -y ∈ Ga := fun y hy =>
    ⟨G.Wsymm y hy.1, by simp only [mem_preimage, mem_Ioi, G.Heven y hy.1]; exact hy.2⟩
  obtain ⟨ρ, hρ, -, hρe, ⟨V, hV, hKV, hV1⟩, hts⟩ :=
    exists_cutoff_even G.Kcpt hGa hKGa G.Ksymm hGas
  exact ⟨⟨ρ, hρ, hρe, hts.trans inter_subset_left, V ∩ Ga, hV.inter hGa,
    fun y hy => ⟨hKV hy, hKGa hy⟩, fun y hy => hV1 y hy.1, fun y hy => hy.2⟩⟩

variable {G} (C : G.Cut)

def β₀ (y : Phase) : Phase →L[ℝ] ℝ := (C.ρ y * G.H y + (1 - C.ρ y)) • lamL y
def β₁ (y : Phase) : Phase →L[ℝ] ℝ := C.ρ y • pullL G.Ψ0 y + (1 - C.ρ y) • β₀ C y
def αF (p : ℝ × Phase) : Phase →L[ℝ] ℝ := (1 - sT p.1) • β₀ C p.2 + sT p.1 • β₁ C p.2

lemma β₀_smooth : ContDiff ℝ ∞ (β₀ C) :=
  ((cutoff_smul_contDiff (F := G.H) G.Wopen C.smooth C.tsupp G.Hsmooth).add
    (contDiff_const.sub C.smooth)).smul lamL.contDiff

lemma pull_smooth {y : Phase} (hy : y ∈ G.W) : ContDiffAt ℝ ∞ (pullL G.Ψ0) y :=
  (lamL.contDiff.contDiffAt.comp y (G.Ψsmooth y hy)).clm_comp
    (fderiv_contDiffAt_of_open G.Wopen G.Ψsmooth hy)

lemma β₁_smooth : ContDiff ℝ ∞ (β₁ C) :=
  (cutoff_smul_contDiff G.Wopen C.smooth C.tsupp fun y hy => pull_smooth hy).add
    ((contDiff_const.sub C.smooth).smul (β₀_smooth C))

lemma αF_smooth : ContDiff ℝ ∞ (αF C) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × Phase => sT p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hs).smul ((β₀_smooth C).comp contDiff_snd)).add
    (hs.smul ((β₁_smooth C).comp contDiff_snd))

lemma β₀_near {y : Phase} (hy : y ∈ C.V) : β₀ C =ᶠ[𝓝 y] fun y => G.H y • lamL y := by
  filter_upwards [C.isOpen.mem_nhds hy] with z hz
  simp [β₀, C.one z hz]

lemma β₁_near {y : Phase} (hy : y ∈ C.V) : β₁ C =ᶠ[𝓝 y] pullL G.Ψ0 := by
  filter_upwards [C.isOpen.mem_nhds hy] with z hz
  simp [β₁, C.one z hz]

lemma β_core {y : Phase} (hy : y ∈ G.K) : β₁ C y = β₀ C y := by
  have hyV : y ∈ C.V := C.core hy
  rw [(β₁_near C hyV).eq_of_nhds, (β₀_near C hyV).eq_of_nhds, G.match' y hy]

lemma αF_slice (t : ℝ) : (fun y => αF C (t, y)) = (1 - sT t) • β₀ C + sT t • β₁ C := by
  funext y; rfl

lemma kappa_αF (t : ℝ) (z : Phase) :
    (gin (αF C) (t, z)).κ z =
      (GrayIn.mk (αF C (t, z)) 0 ((1 - sT t) • fderiv ℝ (β₀ C) z + sT t • fderiv ℝ (β₁ C) z)).κ z := by
  have hd := (αF_smooth C).differentiable (by simp)
  have h0 := (β₀_smooth C).differentiable (by simp)
  have h1 := (β₁_smooth C).differentiable (by simp)
  have hB : (fderiv ℝ (αF C) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) =
      (1 - sT t) • fderiv ℝ (β₀ C) z + sT t • fderiv ℝ (β₁ C) z := by
    rw [partial_clm hd, αF_slice, fderiv_add ((h0 z).const_smul _) ((h1 z).const_smul _),
      fderiv_const_smul (h0 z), fderiv_const_smul (h1 z)]
  simp only [gin, hB]
  rfl

lemma kappa_αF_core {z : Phase} (hz : z ∈ G.K) {t : ℝ} : 0 < (gin (αF C) (t, z)).κ z := by
  have hzV : z ∈ C.V := C.core hz
  have hzn : nrm z = 1 := (mem_sphere_iff _).1 (G.Ksph hz)
  have hA : αF C (t, z) = β₀ C z := by
    show (1 - sT t) • β₀ C z + sT t • β₁ C z = β₀ C z
    rw [β_core C hz]; rw [← add_smul]; simp
  have hβ0z : β₀ C z = G.H z • lamL z := (β₀_near C hzV).eq_of_nhds
  have hD0 : fderiv ℝ (β₀ C) z = fderiv ℝ (fun y => G.H y • lamL y) z :=
    (β₀_near C hzV).fderiv_eq
  have hD1 : fderiv ℝ (β₁ C) z = fderiv ℝ (pullL G.Ψ0) z := (β₁_near C hzV).fderiv_eq
  rw [kappa_αF C, hA, hD0, hD1,
    kappa_comb _ _ 0 0 (fderiv ℝ (fun y => G.H y • lamL y) z) (fderiv ℝ (pullL G.Ψ0) z)]
  have hHd : DifferentiableAt ℝ G.H z := (G.Hsmooth z (G.KW hz)).differentiableAt (by simp)
  have k0 : (GrayIn.mk (β₀ C z) 0 (fderiv ℝ (fun y => G.H y • lamL y) z)).κ z =
      G.H z ^ 2 / 2 := by
    rw [hβ0z, kappa_scaled hHd, Tz_frame hzn]; ring
  have hpz : pullL G.Ψ0 z = β₀ C z := by
    rw [← (β₁_near C hzV).eq_of_nhds, β_core C hz]
  have k1 : (GrayIn.mk (β₀ C z) 0 (fderiv ℝ (pullL G.Ψ0) z)).κ z =
      (gin (pullFam G.Ψ0) (t, z)).κ z := by
    have hdiff : DifferentiableAt ℝ (pullL G.Ψ0) z :=
      (pull_smooth (G.KW hz)).differentiableAt (by simp)
    rw [show pullFam G.Ψ0 = fun p : ℝ × Phase => pullL G.Ψ0 p.2 from rfl,
      gin_static hdiff t, hpz]
  rw [k0, k1]
  have hH : 0 < G.H z := (C.Vsub hzV).2
  have hk1 := G.kappa z hz t
  have hs1 := Real.smoothTransition.le_one t
  rcases eq_or_lt_of_le hs1 with h | h
  · rw [h]; simpa using hk1
  · have : 0 < 1 - sT t := by linarith
    have := Real.smoothTransition.nonneg t
    positivity

lemma kappa_clamp (t : ℝ) (z : Phase) :
    (gin (αF C) (t, z)).κ z = (gin (αF C) (clamp01 t, z)).κ z := by
  have hA : αF C (clamp01 t, z) = αF C (t, z) := by simp only [αF, sT_clamp]
  rw [kappa_αF C, kappa_αF C, sT_clamp, hA]

def Oκ : Set Phase := {z | ∀ t ∈ Icc (0:ℝ) 1, 0 < (gin (αF C) (t, z)).κ z} ∩ C.V

lemma Oκ_open : IsOpen (Oκ C) := by
  have hκ : Continuous fun p : ℝ × Phase => (gin (αF C) p).κ p.2 :=
    (κ_smooth (αF_smooth C)).continuous
  have hP : IsOpen {p : ℝ × Phase | 0 < (gin (αF C) p).κ p.2} := isOpen_lt continuous_const hκ
  refine IsOpen.inter ?_ C.isOpen
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨u, v, -, hv, hu1, hzv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hP
    (fun p hp => by
      obtain ⟨ht, hp2⟩ := hp
      rw [mem_singleton_iff] at hp2
      show 0 < (gin (αF C) p).κ p.2
      rw [show p = (p.1, z) from Prod.ext rfl hp2]
      exact hz p.1 ht)
  refine ⟨v, fun z' hz' t ht => ?_, hv, hzv rfl⟩
  have := huv (Set.mk_mem_prod (hu1 ht) hz')
  exact this

lemma fderiv_Ψ0_neg {y : Phase} (hy : y ∈ G.W) : fderiv ℝ G.Ψ0 (-y) = fderiv ℝ G.Ψ0 y := by
  have hy' := G.Wsymm y hy
  have hev : (G.Ψ0 ∘ Neg.neg) =ᶠ[𝓝 y] (Neg.neg ∘ G.Ψ0) := by
    filter_upwards [G.Wopen.mem_nhds hy] with x hx
    simp [G.Ψodd x hx]
  have hd1 : DifferentiableAt ℝ G.Ψ0 (-y) := (G.Ψsmooth _ hy').differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ G.Ψ0 y := (G.Ψsmooth y hy).differentiableAt (by simp)
  have h1 : HasFDerivAt (G.Ψ0 ∘ Neg.neg) ((fderiv ℝ G.Ψ0 (-y)).comp
      (-ContinuousLinearMap.id ℝ Phase)) y :=
    hd1.hasFDerivAt.comp y (hasFDerivAt_id y).neg
  have h2 : HasFDerivAt (Neg.neg ∘ G.Ψ0) (-fderiv ℝ G.Ψ0 y) y := hd2.hasFDerivAt.neg
  have := (h1.congr_of_eventuallyEq hev.symm).unique h2
  refine ContinuousLinearMap.ext fun v => ?_
  have hv := congrArg (fun L : Phase →L[ℝ] Phase => L (-v)) this
  simpa using hv

lemma pull_neg {y : Phase} (hy : y ∈ G.W) : pullL G.Ψ0 (-y) = -pullL G.Ψ0 y := by
  ext v
  simp only [pullL_apply, ContinuousLinearMap.neg_apply, fderiv_Ψ0_neg hy, G.Ψodd y hy]
  simp only [phaseRadialContact, phaseSymplecticForm, Pi.neg_apply]; ring

lemma ρ_zero_of_notMem {y : Phase} (hy : y ∉ G.W) : C.ρ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (C.tsupp h)

lemma β₀_odd (y : Phase) : β₀ C (-y) = -β₀ C y := by
  have h : C.ρ y * G.H (-y) = C.ρ y * G.H y := by
    by_cases hy : y ∈ G.W
    · rw [G.Heven y hy]
    · rw [ρ_zero_of_notMem C hy, zero_mul, zero_mul]
  simp only [β₀, C.even, h, map_neg, smul_neg]

lemma β₁_odd (y : Phase) : β₁ C (-y) = -β₁ C y := by
  have h : C.ρ y • pullL G.Ψ0 (-y) = -(C.ρ y • pullL G.Ψ0 y) := by
    by_cases hy : y ∈ G.W
    · rw [pull_neg hy, smul_neg]
    · rw [ρ_zero_of_notMem C hy, zero_smul, zero_smul, neg_zero]
  simp only [β₁, C.even, h, β₀_odd C, smul_neg, neg_add]

lemma αF_odd (t : ℝ) (y : Phase) : αF C (t, -y) = -αF C (t, y) := by
  simp only [αF, β₀_odd C, β₁_odd C, smul_neg, neg_add]

lemma αF_Ad_core {c : Phase} (hc : c ∈ G.K) (t : ℝ) : fderiv ℝ (αF C) (t, c) (1, 0) = 0 := by
  have hd := ((αF_smooth C).differentiable (by simp) (t, c)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => ((s, c) : ℝ × Phase)) ((1 : ℝ), (0 : Phase)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  have h1 := hd.comp_hasDerivAt t hl
  have hconst : (αF C ∘ fun s : ℝ => ((s, c) : ℝ × Phase)) = fun _ => β₀ C c := by
    funext s
    simp only [Function.comp_apply, αF, β_core C hc, ← add_smul]
    simp
  rw [hconst] at h1
  exact h1.unique (hasDerivAt_const t _)

end GermData

open GermData in
/-- **Relative germ theorem.** -/
theorem germ_theorem (G : GermData) :
    ∃ Ψ : Phase → Phase, ∃ V : Set Phase, IsOpen V ∧ G.K ⊆ V ∧ (∀ y ∈ V, -y ∈ V) ∧
      (∀ y ∈ G.K, Ψ y = G.Ψ0 y) ∧
      ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
        Ψ (-y) = -Ψ y ∧ ∃ a : ℝ, 0 < a ∧ ∀ v : Phase, phaseDot y v = 0 →
          phaseRadialContact (Ψ y) (fderiv ℝ Ψ y v) = a * phaseRadialContact y v := by
  obtain ⟨C⟩ := Cut.exists' G
  set K := G.K
  have hK := G.Kcpt
  set O := GermData.Oκ C
  have hO := GermData.Oκ_open C
  have hKO : K ⊆ O := fun y hy => ⟨fun t _ => kappa_αF_core C hy, C.core hy⟩
  set O' := O ∩ Neg.neg ⁻¹' O
  have hO' : IsOpen O' := hO.inter (hO.preimage continuous_neg)
  have hKO' : K ⊆ O' := fun y hy => ⟨hKO hy, hKO (G.Ksymm y hy)⟩
  have hO's : ∀ y ∈ O', -y ∈ O' := fun y hy => ⟨hy.2, by simpa using hy.1⟩
  set Oρ := {y : Phase | nrm y ≠ 0} ∩ ν ⁻¹' O'
  have hνc : ContinuousOn ν {y : Phase | nrm y ≠ 0} := fun y hy =>
    (ν_contDiffAt hy).continuousAt.continuousWithinAt
  have hOρ : IsOpen Oρ :=
    hνc.isOpen_inter_preimage (isOpen_ne_fun nrm_contDiff.continuous continuous_const) hO'
  have hKOρ : K ⊆ Oρ := fun y hy => by
    have hs := G.Ksph hy
    refine ⟨by show nrm y ≠ 0; rw [(mem_sphere_iff y).1 hs]; norm_num, ?_⟩
    show ν y ∈ O'; rw [ν_of_sphere hs]; exact hKO' hy
  have hOρs : ∀ y ∈ Oρ, -y ∈ Oρ := fun y hy =>
    ⟨by show nrm (-y) ≠ 0; rw [nrm_neg]; exact hy.1, by
      show ν (-y) ∈ O'; rw [ν_neg]; exact hO's _ hy.2⟩
  obtain ⟨ρ, hρ, -, hρe, ⟨Vρ, hVρ, hKVρ, hVρ1⟩, hts⟩ :=
    exists_cutoff_even hK hOρ hKOρ G.Ksymm hOρs
  have hLG : LocalGrayData (GermData.αF C) ρ O' :=
    { smooth := GermData.αF_smooth C
      ρsmooth := hρ
      contact := fun t z _ hzO => by
        rw [GermData.kappa_clamp C]
        exact (hzO.1.1 _ (clamp01_mem t)).ne'
      supp := fun y hy _ => (hts hy).2 }
  set X := grayXρ (GermData.αF C) ρ
  have hX : CField X 2 := grayXρ_cfield hLG
  have hXodd : ∀ t y, X t (-y) = -X t y := grayXρ_odd hLG (GermData.αF_odd C) hρe
  have hfix : ∀ t, ∀ c ∈ K, X t c = 0 := by
    intro t c hc
    show grayXρ (GermData.αF C) ρ t c = 0
    rw [grayXρ_sphere_eq (G.Ksph hc)]
    have h0 : (gin (GermData.αF C) (t, c)).Ad = 0 := αF_Ad_core C hc t
    rw [GrayIn.X_eq_zero_of_Ad _ _ h0, smul_zero]
  obtain ⟨V, hV, hKV, hstay⟩ := flowC_stay hX hK hVρ hKVρ hfix
  set φ := flowC X 1
  refine ⟨G.Ψ0 ∘ φ, V ∩ Neg.neg ⁻¹' V, hV.inter (hV.preimage continuous_neg),
    fun y hy => ⟨hKV hy, by simpa using hKV (G.Ksymm y hy)⟩,
    fun y hy => ⟨hy.2, by simpa using hy.1⟩, ?_, ?_⟩
  · intro c hc
    simp only [Function.comp_apply, φ]
    rw [flowC_fixed hX (fun s => hfix s c hc)]
  · rintro y ⟨⟨hyV, -⟩, hyS⟩
    have hT : ∀ t y, phaseDot y (X t y) = 0 := extend_perp
    have hφS : ∀ t, flowC X t y ∈ unitThreeSphere := fun t => by
      have hyS' := hyS
      rw [mem_sphere_iff] at hyS' ⊢; rw [flowC_nrm hX hT, hyS']
    have hinV : ∀ t ∈ Icc (0:ℝ) 1, flowC X t y ∈ C.V := fun t ht => by
      have h1 := hstay t ht y hyV
      have h2 : flowC X t y ∈ tsupport ρ := subset_tsupport _ (by
        simp only [Function.mem_support, hVρ1 _ h1]; norm_num)
      have h3 := (hts h2).2
      rw [mem_preimage, ν_of_sphere (hφS t)] at h3
      exact h3.1.2
    have hy0 : flowC X 0 y = y := flowC_zero hX y
    have hyCV : y ∈ C.V := by have := hinV 0 ⟨le_rfl, zero_le_one⟩; rwa [hy0] at this
    have hφCV : φ y ∈ C.V := hinV 1 ⟨zero_le_one, le_rfl⟩
    have hφW : φ y ∈ G.W := (C.Vsub hφCV).1
    have hΨs := G.Ψsmooth _ hφW
    have hφs : ContDiffAt ℝ ∞ φ y := (flowC_contDiff' hX 1).contDiffAt
    refine ⟨hΨs.comp y hφs, ?_, ?_, ?_⟩
    · show G.Ψ0 (φ y) ∈ unitThreeSphere
      rw [mem_sphere_iff, G.Ψnrm _ hφW]; exact (mem_sphere_iff _).1 (hφS 1)
    · show G.Ψ0 (φ (-y)) = -G.Ψ0 (φ y)
      rw [show φ (-y) = -φ y from flowC_neg hX hXodd 1 y, G.Ψodd _ hφW]
    · have hρ1 : ∀ t ∈ Icc (0:ℝ) 1, ρ (flowC (grayXρ (GermData.αF C) ρ) t y) = 1 := fun t ht =>
        hVρ1 _ (hstay t ht y hyV)
      obtain ⟨f, hf, hfv⟩ := gray_local hLG hyS hρ1
      refine ⟨f * G.H y, mul_pos hf (C.Vsub hyCV).2, fun v hv => ?_⟩
      have hchain : fderiv ℝ (G.Ψ0 ∘ φ) y v = fderiv ℝ G.Ψ0 (φ y) (fderiv ℝ φ y v) := by
        rw [fderiv_comp y (hΨs.differentiableAt (by simp)) (hφs.differentiableAt (by simp))]
        rfl
      rw [hchain]
      have h := hfv v hv
      have h1 : GermData.αF C (1, φ y) = pullL G.Ψ0 (φ y) := by
        simp only [GermData.αF, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_smul, zero_add,
          one_smul]
        exact (GermData.β₁_near C hφCV).eq_of_nhds
      have h0 : GermData.αF C (0, y) = G.H y • lamL y := by
        simp only [GermData.αF, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, one_smul, zero_smul,
          add_zero]
        exact (GermData.β₀_near C hyCV).eq_of_nhds
      rw [h1, h0] at h
      simp only [pullL_apply, ContinuousLinearMap.smul_apply, lamL_apply, smul_eq_mul] at h
      show phaseRadialContact (G.Ψ0 (φ y)) _ = _
      rw [h]; ring

end

end SphereFlow

end

section
-- from Scratch/SG3.lean

/-!
# Blueprint Lemma 2.3, part 2: tubular maps of spheres

A sphere in `S³` is parametrized by `f` on the standard sphere `S₀ = S³ ∩ {y₃ = 0}`, together with
a transverse field `N` along it. Its tubular map is

  `TS f N q = |e q| · ν(f(ν(e q)) + q₃ N(ν(e q)))`,  `e q = (q₀, q₁, q₂, 0)`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- The antipodal symmetry of parameters (it swaps the two sides of the sphere). -/
def σs (q : Phase) : Phase := -q

lemma eP_contDiff : ContDiff ℝ ∞ eP := by
  unfold eP; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma σs_contDiff : ContDiff ℝ ∞ σs := contDiff_neg

lemma eP_σs (q : Phase) : eP (σs q) = -eP q := by
  ext i; fin_cases i <;> simp [eP, σs]

lemma σs_σs (q : Phase) : σs (σs q) = q := neg_neg q

lemma ν_eP_mem {q : Phase} (hq : nrm (eP q) ≠ 0) : ν (eP q) ∈ S0 := by
  refine ⟨(mem_sphere_iff _).1 (ν_mem hq), ?_⟩
  simp [ν, eP]

lemma S0_sphere {x : Phase} (hx : x ∈ S0) : x ∈ unitThreeSphere := (mem_sphere_iff x).2 hx.1

lemma S0_neg {x : Phase} (hx : x ∈ S0) : -x ∈ S0 := ⟨by rw [nrm_neg]; exact hx.1, by simp [hx.2]⟩

lemma eP_of_S0 {x : Phase} (hx : x ∈ S0) : eP x = x := by
  ext i; fin_cases i <;> simp [eP, hx.2]

lemma S0_isCompact : IsCompact S0 := by
  have hc : IsClosed S0 :=
    (isClosed_eq nrm_contDiff.continuous continuous_const).inter
      (isClosed_eq (continuous_apply 3) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : ‖y‖ ^ 2 ≤ 1 := by rw [← hy.1]; exact norm_sq_le_nrm y
  nlinarith [norm_nonneg y]

variable {f N : Phase → Phase}

lemma TS_arg_nrm (hS : SSurf f N) {q : Phase} (hq : nrm (eP q) ≠ 0) :
    nrm (f (ν (eP q)) + q 3 • N (ν (eP q))) ≠ 0 := by
  have hx := ν_eP_mem hq
  have h1 : nrm (f (ν (eP q))) = 1 := (mem_sphere_iff _).1 (hS.sphere _ hx)
  have hp := hS.perp _ hx
  rw [nrm_add_smul _ _ _ hp, h1]; nlinarith [nrm_nonneg (N (ν (eP q))), sq_nonneg (q 3)]

lemma TS_contDiffAt (hS : SSurf f N) {q : Phase} (hq : nrm (eP q) ≠ 0) :
    ContDiffAt ℝ ∞ (TS f N) q := by
  have hx := ν_eP_mem hq
  have he : ContDiffAt ℝ ∞ (fun q => nrm (eP q)) q := (nrm_contDiff.comp eP_contDiff).contDiffAt
  have hνe : ContDiffAt ℝ ∞ (fun q => ν (eP q)) q :=
    ContDiffAt.comp (g := ν) q (ν_contDiffAt hq) eP_contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun q => f (ν (eP q))) q :=
    ContDiffAt.comp (g := f) q (hS.smooth _ hx) hνe
  have hN : ContDiffAt ℝ ∞ (fun q => N (ν (eP q))) q :=
    ContDiffAt.comp (g := N) q (hS.nsmooth _ hx) hνe
  have h3 : ContDiffAt ℝ ∞ (fun q : Phase => q 3) q := (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
  have harg : ContDiffAt ℝ ∞ (fun q => f (ν (eP q)) + q 3 • N (ν (eP q))) q := hf.add (h3.smul hN)
  exact (he.sqrt hq).smul (ContDiffAt.comp (g := ν) q (ν_contDiffAt (TS_arg_nrm hS hq)) harg)

lemma TS_nrm (hS : SSurf f N) {q : Phase} (hq : nrm (eP q) ≠ 0) :
    nrm (TS f N q) = nrm (eP q) := by
  rw [TS, nrm_smul, (mem_sphere_iff _).1 (ν_mem (TS_arg_nrm hS hq)), mul_one,
    Real.sq_sqrt (nrm_nonneg _)]

lemma TS_core (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) : TS f N x = f x := by
  have hx3 : x 3 = 0 := hx.2
  rw [TS, eP_of_S0 hx, hx.1, Real.sqrt_one, one_smul, ν_of_sphere (S0_sphere hx), hx3, zero_smul,
    add_zero, ν_of_sphere (hS.sphere x hx)]

lemma TS_σs (hS : SSurf f N) {q : Phase} (hq : nrm (eP q) ≠ 0) : TS f N (σs q) = -TS f N q := by
  have hx := ν_eP_mem hq
  have h3 : σs q 3 = -q 3 := by simp [σs]
  rw [TS, TS, eP_σs, nrm_neg, ν_neg, hS.odd _ hx, hS.neven _ hx, h3, neg_smul,
    show -f (ν (eP q)) + -(q 3 • N (ν (eP q))) = -(f (ν (eP q)) + q 3 • N (ν (eP q))) by abel,
    ν_neg, smul_neg]

/-! ### Cut-off -/

def TSc (f N : Phase → Phase) (q : Phase) : Phase := χc (nrm (eP q)) • TS f N q

lemma TSc_contDiff (hS : SSurf f N) : ContDiff ℝ ∞ (TSc f N) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hn : Continuous fun q : Phase => nrm (eP q) := (nrm_contDiff.comp eP_contDiff).continuous
  rcases lt_or_ge (nrm (eP q)) (1/2) with h | h
  · have hev : TSc f N =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isOpen_lt hn continuous_const).mem_nhds h] with q' hq'
      simp [TSc, χc_low (le_of_lt hq')]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  have hq : nrm (eP q) ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  exact ((χc_contDiff.comp (nrm_contDiff.comp eP_contDiff)).contDiffAt).smul (TS_contDiffAt hS hq)

lemma TSc_eventuallyEq {q : Phase} (hq : nrm (eP q) ∈ Ioo (3/4 : ℝ) (5/4)) :
    TSc f N =ᶠ[𝓝 q] TS f N := by
  have hn : Continuous fun q : Phase => nrm (eP q) := (nrm_contDiff.comp eP_contDiff).continuous
  filter_upwards [(isOpen_Ioo.preimage hn).mem_nhds hq] with q' hq'
  simp only [TSc, χc_one ⟨hq'.1.le, hq'.2.le⟩, one_smul]

end

end SphereFlow

end

section
-- from Scratch/SG4.lean

/-!
# Blueprint Lemma 2.3, part 3: derivatives along the core sphere and the tube
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {f N : Phase → Phase}

lemma TS_differentiableAt (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) :
    DifferentiableAt ℝ (TS f N) x := by
  have hq : nrm (eP x) ≠ 0 := by rw [eP_of_S0 hx, hx.1]; norm_num
  exact (TS_contDiffAt hS hq).differentiableAt (by simp)

lemma TS_d_radial (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) :
    fderiv ℝ (TS f N) x x = f x := by
  refine fderiv_line (TS_differentiableAt hS hx) ?_
  have hev : (fun s : ℝ => TS f N (x + s • x)) =ᶠ[𝓝 0] fun s => (1 + s) • f x := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have hs' : 0 < 1 + s := by simp at hs; linarith
    have hq : x + s • x = (1 + s) • x := by rw [add_smul, one_smul]
    have he : eP ((1 + s) • x) = (1 + s) • x := by
      rw [show (1 + s) • x = (1 + s) • eP x by rw [eP_of_S0 hx]]
      ext i; fin_cases i <;> simp [eP]
    have hn : nrm ((1 + s) • x) = (1 + s) ^ 2 := by rw [nrm_smul, hx.1, mul_one]
    have hν : ν ((1 + s) • x) = x := by
      simp only [ν, hn, Real.sqrt_sq hs'.le, smul_smul, inv_mul_cancel₀ hs'.ne', one_smul]
    rw [hq, TS, he, hn, Real.sqrt_sq hs'.le, hν]
    have h3 : ((1 + s) • x) 3 = 0 := by simp [hx.2]
    rw [h3, zero_smul, add_zero, ν_of_sphere (hS.sphere x hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const (f x)

lemma TS_d_N (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) :
    fderiv ℝ (TS f N) x dB = N x := by
  refine fderiv_line (TS_differentiableAt hS hx) ?_
  have hfun : (fun s : ℝ => TS f N (x + s • dB)) = fun s => ν (f x + s • N x) := by
    funext s
    have he : eP (x + s • dB) = x := by
      rw [← eP_of_S0 hx]; ext i; fin_cases i <;> simp [eP, dB]
    have h3 : (x + s • dB) 3 = s := by simp [dB, hx.2]
    rw [TS, he, hx.1, Real.sqrt_one, one_smul, ν_of_sphere (S0_sphere hx), h3]
  rw [hfun]
  exact ν_line ((mem_sphere_iff _).1 (hS.sphere x hx)) (hS.perp x hx)

lemma TS_d_tangent (hS : SSurf f N) {x w : Phase} (hx : x ∈ S0) (hw : phaseDot x w = 0)
    (hw3 : w 3 = 0) : fderiv ℝ (TS f N) x w = fderiv ℝ f x w := by
  refine fderiv_line (TS_differentiableAt hS hx) ?_
  set c : ℝ → Phase := fun s => ν (x + s • w)
  have hc : HasDerivAt c w 0 := ν_line hx.1 hw
  have hn : ∀ s, nrm (x + s • w) = 1 + s ^ 2 * nrm w := fun s => by
    rw [nrm_add_smul x w s hw, hx.1]
  have hpos : ∀ s, 0 < nrm (x + s • w) := fun s => by
    rw [hn]; nlinarith [nrm_nonneg w, sq_nonneg s]
  have hcS0 : ∀ s, c s ∈ S0 := fun s => by
    refine ⟨(mem_sphere_iff _).1 (ν_mem (hpos s).ne'), ?_⟩
    simp [c, ν, hx.2, hw3]
  have hfun : (fun s : ℝ => TS f N (x + s • w)) =
      fun s => Real.sqrt (nrm (x + s • w)) • f (c s) := by
    funext s
    have he : eP (x + s • w) = x + s • w := by
      ext i; fin_cases i <;> simp [eP, hx.2, hw3]
    have h3 : (x + s • w) 3 = 0 := by simp [hx.2, hw3]
    rw [TS, he, h3, zero_smul, add_zero, ν_of_sphere (hS.sphere _ (hcS0 s))]
  rw [hfun]
  have hc0 : c 0 = x := by simp [c, ν_of_sphere (S0_sphere hx)]
  have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hS.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s => f (c s)) (fderiv ℝ f x w) 0 :=
    hfd.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (nrm (x + s • w))) 0 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
    have := (nrm_hasDerivAt_comp hl).sqrt (hpos 0).ne'
    simpa [hw] using this
  have key := hr.smul h1
  have e : Real.sqrt (nrm (x + (0:ℝ) • w)) • fderiv ℝ f x w + (0:ℝ) • f (c 0) =
      fderiv ℝ f x w := by simp [hx.1]
  rw [e] at key
  exact key

/-! ### Injectivity from a nonzero determinant -/

lemma injective_of_detL {M : Phase →L[ℝ] Phase} (h : detL M ≠ 0) : Function.Injective M := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h'; push Not at h'; exact hne (funext h')
  have key : ∀ b c d : Phase, detL M * det4 v b c d = 0 := by
    intro b c d
    rw [← det4_map, hv]
    simp [det4]
  fin_cases i
  · have := key (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1)
    simp [det4] at this; tauto
  · have := key (Pi.single 0 1) (Pi.single 2 1) (Pi.single 3 1)
    simp [det4] at this; tauto
  · have := key (Pi.single 0 1) (Pi.single 1 1) (Pi.single 3 1)
    simp [det4] at this; tauto
  · have := key (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
    simp [det4] at this; tauto

lemma equiv_of_detL {M : Phase →L[ℝ] Phase} (h : detL M ≠ 0) :
    ∃ e : Phase ≃L[ℝ] Phase, M = (e : Phase →L[ℝ] Phase) :=
  ⟨(LinearEquiv.ofInjectiveEndo _ (injective_of_detL h)).toContinuousLinearEquiv, by ext v; rfl⟩

/-! ### The tube -/

structure STube (f N : Phase → Phase) where
  U : Set Phase
  g : Phase → Phase
  isOpen : IsOpen U
  core : S0 ⊆ U
  shell : ∀ q ∈ U, nrm (eP q) ∈ Ioo (3/4 : ℝ) (5/4)
  symm : ∀ q ∈ U, σs q ∈ U
  inj : InjOn (TS f N) U
  openImg : IsOpen (TS f N '' U)
  left : ∀ q ∈ U, g (TS f N q) = q
  smooth : ∀ y ∈ TS f N '' U, ContDiffAt ℝ ∞ g y

theorem STube.exists' (hS : SSurf f N) (hdet : ∀ x ∈ S0, detL (fderiv ℝ (TS f N) x) ≠ 0) :
    Nonempty (STube f N) := by
  have hTc := TSc_contDiff hS
  have hcore1 : ∀ c ∈ S0, nrm (eP c) ∈ Ioo (3/4 : ℝ) (5/4) := by
    intro c hc; rw [eP_of_S0 hc, hc.1]; norm_num
  obtain ⟨U₀, hU₀, hCU₀, hU₀i, hU₀img, g, hg, hgs⟩ :=
    Embed.embedding_near_compact hTc S0_isCompact
      (fun c hc c' hc' h => by
        rw [(TSc_eventuallyEq (hcore1 c hc)).eq_of_nhds,
          (TSc_eventuallyEq (hcore1 c' hc')).eq_of_nhds, TS_core hS hc, TS_core hS hc'] at h
        exact hS.inj hc hc' h)
      (fun c hc => by
        rw [(TSc_eventuallyEq (hcore1 c hc)).fderiv_eq]
        exact equiv_of_detL (hdet c hc))
  have hn : Continuous fun q : Phase => nrm (eP q) := (nrm_contDiff.comp eP_contDiff).continuous
  set Sh := (fun q : Phase => nrm (eP q)) ⁻¹' Ioo (3/4 : ℝ) (5/4)
  have hSh : IsOpen Sh := isOpen_Ioo.preimage hn
  set U := (U₀ ∩ Sh) ∩ σs ⁻¹' (U₀ ∩ Sh)
  have hUo : IsOpen U := (hU₀.inter hSh).inter ((hU₀.inter hSh).preimage σs_contDiff.continuous)
  have hUsub : U ⊆ U₀ := fun q hq => hq.1.1
  have hTcTm : ∀ q ∈ U, TSc f N q = TS f N q := fun q hq => by
    simp only [TSc, χc_one ⟨(hq.1.2).1.le, (hq.1.2).2.le⟩, one_smul]
  have hσ : ∀ x ∈ S0, σs x = -x := fun x hx => by
    ext i; fin_cases i <;> simp [σs, hx.2]
  refine ⟨⟨U, g, hUo, fun x hx => ⟨⟨hCU₀ hx, hcore1 x hx⟩, ?_⟩, fun q hq => hq.1.2, fun q hq =>
    ⟨hq.2, by show σs (σs q) ∈ U₀ ∩ Sh; rw [σs_σs]; exact hq.1⟩, ?_, ?_, ?_, ?_⟩⟩
  · show σs x ∈ U₀ ∩ Sh
    rw [hσ x hx]; exact ⟨hCU₀ (S0_neg hx), hcore1 _ (S0_neg hx)⟩
  · intro a ha b hb hab
    rw [← hTcTm a ha, ← hTcTm b hb] at hab
    exact hU₀i (hUsub ha) (hUsub hb) hab
  · have : TS f N '' U = TSc f N '' U := image_congr fun q hq => (hTcTm q hq).symm
    rw [this, isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : TSc f N '' U₀ ∈ 𝓝 (TSc f N q) := hU₀img.mem_nhds ⟨q, hUsub hq, rfl⟩
    have hgc : ContinuousAt g (TSc f N q) := (hgs _ ⟨q, hUsub hq, rfl⟩).continuousAt
    have hgq : g (TSc f N q) = q := hg q (hUsub hq)
    have h2 : g ⁻¹' U ∈ 𝓝 (TSc f N q) :=
      hgc.preimage_mem_nhds (by rw [hgq]; exact hUo.mem_nhds hq)
    filter_upwards [h1, h2] with y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := hy1
    rw [mem_preimage, hg x hx] at hy2
    exact ⟨x, hy2, rfl⟩
  · intro q hq
    rw [← hTcTm q hq]; exact hg q (hUsub hq)
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hTcTm q hq]; exact hgs _ ⟨q, hUsub hq, rfl⟩

end

end SphereFlow

end

section
-- from Scratch/SG5.lean

/-!
# Blueprint Lemma 2.3 (Giroux germ theorem for spheres, equivariant, form-matching version)

Let `(f₁, N₁)`, `(f₂, N₂)` be parametrized antipodally symmetric spheres in `S³` with transverse
fields, positively oriented tubes, and `f₁^*λ = h · f₂^*λ` on `TS₀`, `λ(N₁) = h λ(N₂)` along `S₀`
(`h > 0` smooth and even). Then there is a map `Ψ` with `Ψ ∘ f₁ = f₂` on `S₀` which, at sphere
points of a symmetric neighbourhood of `f₁(S₀)`, is smooth, odd, sphere-preserving and contact.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

lemma detL_comp (M L : Phase →L[ℝ] Phase) : detL (M.comp L) = detL M * detL L := by
  simp only [detL, ContinuousLinearMap.comp_apply]
  rw [det4_map]
  rfl

variable {f₁ N₁ f₂ N₂ : Phase → Phase} (hS₁ : SSurf f₁ N₁) (hS₂ : SSurf f₂ N₂)
  (T : STube f₁ N₁)

/-- The comparison map. -/
def Ψs (f₂ N₂ : Phase → Phase) (T : STube f₁ N₁) (y : Phase) : Phase := TS f₂ N₂ (T.g y)

def STube.W (T : STube f₁ N₁) : Set Phase := TS f₁ N₁ '' T.U

lemma STube.shell_ne {q : Phase} (hq : q ∈ T.U) : nrm (eP q) ≠ 0 := by
  have := (T.shell q hq).1; intro h; rw [h] at this; norm_num at this

include hS₁ in
lemma STube.g_core {x : Phase} (hx : x ∈ S0) : T.g (f₁ x) = x := by
  rw [← TS_core hS₁ hx, T.left x (T.core hx)]

include hS₁ in
lemma STube.core_mem {x : Phase} (hx : x ∈ S0) : f₁ x ∈ T.W :=
  ⟨x, T.core hx, TS_core hS₁ hx⟩

include hS₁ hS₂ in
lemma Ψs_core {x : Phase} (hx : x ∈ S0) : Ψs f₂ N₂ T (f₁ x) = f₂ x := by
  rw [Ψs, T.g_core hS₁ hx, TS_core hS₂ hx]

include hS₂ in
lemma Ψs_smooth {y : Phase} (hy : y ∈ T.W) : ContDiffAt ℝ ∞ (Ψs f₂ N₂ T) y := by
  obtain ⟨q, hq, rfl⟩ := hy
  have hg := T.smooth _ ⟨q, hq, rfl⟩
  have hT := TS_contDiffAt hS₂ (T.shell_ne hq)
  rw [← T.left q hq] at hT
  exact hT.comp _ hg

include hS₁ hS₂ in
lemma Ψs_nrm {y : Phase} (hy : y ∈ T.W) : nrm (Ψs f₂ N₂ T y) = nrm y := by
  obtain ⟨q, hq, rfl⟩ := hy
  rw [Ψs, T.left q hq, TS_nrm hS₂ (T.shell_ne hq), TS_nrm hS₁ (T.shell_ne hq)]

include hS₁ in
lemma STube.neg_mem {y : Phase} (hy : y ∈ T.W) : -y ∈ T.W := by
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨σs q, T.symm q hq, TS_σs hS₁ (T.shell_ne hq)⟩

include hS₁ in
lemma STube.g_neg {y : Phase} (hy : y ∈ T.W) : T.g (-y) = σs (T.g y) := by
  obtain ⟨q, hq, rfl⟩ := hy
  rw [← TS_σs hS₁ (T.shell_ne hq), T.left _ (T.symm q hq), T.left q hq]

include hS₁ hS₂ in
lemma Ψs_odd {y : Phase} (hy : y ∈ T.W) : Ψs f₂ N₂ T (-y) = -Ψs f₂ N₂ T y := by
  rw [Ψs, T.g_neg hS₁ hy, Ψs]
  obtain ⟨q, hq, rfl⟩ := hy
  rw [T.left q hq]
  exact TS_σs hS₂ (T.shell_ne hq)

include hS₁ hS₂ in
lemma Ψs_chain {x : Phase} (hx : x ∈ S0) (p : Phase) :
    fderiv ℝ (Ψs f₂ N₂ T) (f₁ x) (fderiv ℝ (TS f₁ N₁) x p) = fderiv ℝ (TS f₂ N₂) x p := by
  have hq : x ∈ T.U := T.core hx
  have hev : (Ψs f₂ N₂ T ∘ TS f₁ N₁) =ᶠ[𝓝 x] TS f₂ N₂ := by
    filter_upwards [T.isOpen.mem_nhds hq] with q hq'
    simp [Ψs, T.left q hq']
  have hΨd : DifferentiableAt ℝ (Ψs f₂ N₂ T) (TS f₁ N₁ x) := by
    rw [TS_core hS₁ hx]
    exact (Ψs_smooth hS₂ T (T.core_mem hS₁ hx)).differentiableAt (by simp)
  have h := fderiv_comp x hΨd (TS_differentiableAt hS₁ hx)
  rw [hev.fderiv_eq] at h
  rw [h, ContinuousLinearMap.comp_apply, TS_core hS₁ hx]

/-- Decomposition of a parameter vector at a core point. -/
lemma param_decomp_S0 {x : Phase} (hx : x ∈ S0) (p : Phase) :
    p = phaseDot p x • x + (p - phaseDot p x • x - p 3 • dB) + p 3 • dB ∧
      phaseDot x (p - phaseDot p x • x - p 3 • dB) = 0 ∧ (p - phaseDot p x • x - p 3 • dB) 3 = 0 := by
  have h1 : nrm x = 1 := hx.1
  have h3 : x 3 = 0 := hx.2
  have hdB : phaseDot x dB = x 3 := by simp [phaseDot, dB]
  refine ⟨by abel, ?_, ?_⟩
  · rw [phaseDot_sub_right, phaseDot_sub_right, phaseDot_smul_right, phaseDot_smul_right, hdB, h3,
      show phaseDot x x = nrm x from rfl, h1, phaseDot_comm x p]
    ring
  · simp [dB, h3]

end

end SphereFlow

end

section
-- from Scratch/SG6.lean

/-!
# Blueprint Lemma 2.3: the theorem
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {f₁ N₁ f₂ N₂ : Phase → Phase} (hS₁ : SSurf f₁ N₁) (hS₂ : SSurf f₂ N₂)
  (T : STube f₁ N₁) {h : Phase → ℝ}

/-- The scaling function on the tube. -/
def Hs (h : Phase → ℝ) (T : STube f₁ N₁) (y : Phase) : ℝ := (h (ν (eP (T.g y))))⁻¹

lemma STube.νeP_mem {y : Phase} (hy : y ∈ T.W) : ν (eP (T.g y)) ∈ S0 := by
  obtain ⟨q, hq, rfl⟩ := hy
  rw [T.left q hq]; exact ν_eP_mem (T.shell_ne hq)

lemma Hs_smooth (hh : ∀ x ∈ S0, ContDiffAt ℝ ∞ h x) (hpos : ∀ x ∈ S0, 0 < h x) {y : Phase}
    (hy : y ∈ T.W) : ContDiffAt ℝ ∞ (Hs h T) y := by
  have hm := T.νeP_mem hy
  obtain ⟨q, hq, rfl⟩ := hy
  have hg := T.smooth _ ⟨q, hq, rfl⟩
  have hn : nrm (eP (T.g (TS f₁ N₁ q))) ≠ 0 := by rw [T.left q hq]; exact T.shell_ne hq
  have h1 : ContDiffAt ℝ ∞ (fun y => eP (T.g y)) (TS f₁ N₁ q) :=
    ContDiffAt.comp (g := eP) _ eP_contDiff.contDiffAt hg
  have h2 : ContDiffAt ℝ ∞ (fun y => ν (eP (T.g y))) (TS f₁ N₁ q) :=
    ContDiffAt.comp (g := ν) _ (ν_contDiffAt hn) h1
  have h3 : ContDiffAt ℝ ∞ (fun y => h (ν (eP (T.g y)))) (TS f₁ N₁ q) :=
    ContDiffAt.comp (g := h) _ (hh _ hm) h2
  exact h3.inv (hpos _ hm).ne'

include hS₁ in
lemma Hs_core {x : Phase} (hx : x ∈ S0) : Hs h T (f₁ x) = (h x)⁻¹ := by
  rw [Hs, T.g_core hS₁ hx, eP_of_S0 hx, ν_of_sphere (S0_sphere hx)]

include hS₁ in
lemma Hs_even (heven : ∀ x ∈ S0, h (-x) = h x) {y : Phase} (hy : y ∈ T.W) :
    Hs h T (-y) = Hs h T y := by
  have hm := T.νeP_mem hy
  rw [Hs, Hs, T.g_neg hS₁ hy, eP_σs, ν_neg, heven _ hm]

include hS₁ hS₂ in
/-- `Ψ^*λ = h⁻¹ λ` along the core, as ambient covectors. -/
lemma Ψs_match (hd₁ : ∀ x ∈ S0, detL (fderiv ℝ (TS f₁ N₁) x) ≠ 0)
    (hform : ∀ x ∈ S0, ∀ w, phaseDot x w = 0 → w 3 = 0 →
      phaseRadialContact (f₁ x) (fderiv ℝ f₁ x w) = h x * phaseRadialContact (f₂ x) (fderiv ℝ f₂ x w))
    (hnorm : ∀ x ∈ S0, phaseRadialContact (f₁ x) (N₁ x) = h x * phaseRadialContact (f₂ x) (N₂ x))
    (hpos : ∀ x ∈ S0, 0 < h x) {x : Phase} (hx : x ∈ S0) :
    pullL (Ψs f₂ N₂ T) (f₁ x) = Hs h T (f₁ x) • lamL (f₁ x) := by
  obtain ⟨e, he⟩ := equiv_of_detL (hd₁ x hx)
  ext v
  obtain ⟨p, rfl⟩ : ∃ p, (e : Phase →L[ℝ] Phase) p = v := ⟨e.symm v, by simp⟩
  rw [← he, pullL_apply, Ψs_chain hS₁ hS₂ T hx, Ψs_core hS₁ hS₂ T hx,
    ContinuousLinearMap.smul_apply, lamL_apply, Hs_core hS₁ T hx]
  obtain ⟨hp, hw, hw3⟩ := param_decomp_S0 hx p
  set w := p - phaseDot p x • x - p 3 • dB
  set c := phaseDot p x
  rw [hp]
  simp only [map_add, map_smul, TS_d_radial hS₁ hx, TS_d_radial hS₂ hx, TS_d_N hS₁ hx,
    TS_d_N hS₂ hx, TS_d_tangent hS₁ hx hw hw3, TS_d_tangent hS₂ hx hw hw3]
  have hl : ∀ (z : Phase) (a b : Phase) (r s : ℝ),
      phaseRadialContact z (r • z + a + s • b) = phaseRadialContact z a + s * phaseRadialContact z b := by
    intro z a b r s
    rw [← lamL_apply, map_add, map_add, map_smul, map_smul]
    simp only [lamL_apply, lam_self, smul_eq_mul]; ring
  rw [hl, hl, hform x hx w hw hw3, hnorm x hx, smul_eq_mul]
  have := (hpos x hx).ne'
  field_simp

include hS₁ hS₂ in
lemma Ψs_hom {x : Phase} (hx : x ∈ S0) :
    fderiv ℝ (Ψs f₂ N₂ T) (f₁ x) (f₁ x) = Ψs f₂ N₂ T (f₁ x) := by
  have := Ψs_chain hS₁ hS₂ T hx x
  rw [TS_d_radial hS₁ hx, TS_d_radial hS₂ hx] at this
  rw [this, Ψs_core hS₁ hS₂ T hx]

include hS₁ hS₂ in
lemma Ψs_kappa (hd₁ : ∀ x ∈ S0, detL (fderiv ℝ (TS f₁ N₁) x) ≠ 0)
    (hsame : ∀ x ∈ S0, 0 < detL (fderiv ℝ (TS f₁ N₁) x) * detL (fderiv ℝ (TS f₂ N₂) x))
    {x : Phase} (hx : x ∈ S0) (t : ℝ) :
    0 < (gin (pullFam (Ψs f₂ N₂ T)) (t, f₁ x)).κ (f₁ x) := by
  have hΨ2 : ContDiffAt ℝ 2 (Ψs f₂ N₂ T) (f₁ x) :=
    (Ψs_smooth hS₂ T (T.core_mem hS₁ hx)).of_le (natle' 2)
  rw [kappa_pull_det hΨ2 (Ψs_hom hS₁ hS₂ T hx), Tz_frame ((mem_sphere_iff _).1 (hS₁.sphere x hx))]
  have hcomp : fderiv ℝ (TS f₂ N₂) x =
      (fderiv ℝ (Ψs f₂ N₂ T) (f₁ x)).comp (fderiv ℝ (TS f₁ N₁) x) := by
    ext1 p; rw [ContinuousLinearMap.comp_apply, Ψs_chain hS₁ hS₂ T hx]
  have h2 := hsame x hx
  rw [hcomp, detL_comp] at h2
  have h1 : 0 < detL (fderiv ℝ (TS f₁ N₁) x) ^ 2 := by
    have := hd₁ x hx; positivity
  have : 0 < detL (fderiv ℝ (Ψs f₂ N₂ T) (f₁ x)) := by
    by_contra hneg; push Not at hneg
    have : detL (fderiv ℝ (TS f₁ N₁) x) *
        (detL (fderiv ℝ (Ψs f₂ N₂ T) (f₁ x)) * detL (fderiv ℝ (TS f₁ N₁) x)) =
        detL (fderiv ℝ (Ψs f₂ N₂ T) (f₁ x)) * detL (fderiv ℝ (TS f₁ N₁) x) ^ 2 := by ring
    nlinarith
  linarith

include hS₁ hS₂ in
/-- **Blueprint Lemma 2.3 (Giroux germ theorem, equivariant, for spheres).** -/
theorem sphere_germ (hd₁ : ∀ x ∈ S0, detL (fderiv ℝ (TS f₁ N₁) x) ≠ 0)
    (hsame : ∀ x ∈ S0, 0 < detL (fderiv ℝ (TS f₁ N₁) x) * detL (fderiv ℝ (TS f₂ N₂) x))
    (hh : ∀ x ∈ S0, ContDiffAt ℝ ∞ h x) (hpos : ∀ x ∈ S0, 0 < h x)
    (heven : ∀ x ∈ S0, h (-x) = h x)
    (hform : ∀ x ∈ S0, ∀ w, phaseDot x w = 0 → w 3 = 0 →
      phaseRadialContact (f₁ x) (fderiv ℝ f₁ x w) = h x * phaseRadialContact (f₂ x) (fderiv ℝ f₂ x w))
    (hnorm : ∀ x ∈ S0, phaseRadialContact (f₁ x) (N₁ x) = h x * phaseRadialContact (f₂ x) (N₂ x)) :
    ∃ Ψ : Phase → Phase, ∃ V : Set Phase, IsOpen V ∧ f₁ '' S0 ⊆ V ∧ (∀ y ∈ V, -y ∈ V) ∧
      (∀ x ∈ S0, Ψ (f₁ x) = f₂ x) ∧
      ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
        Ψ (-y) = -Ψ y ∧ ∃ a : ℝ, 0 < a ∧ ∀ v : Phase, phaseDot y v = 0 →
          phaseRadialContact (Ψ y) (fderiv ℝ Ψ y v) = a * phaseRadialContact y v := by
  obtain ⟨T⟩ := STube.exists' hS₁ hd₁
  have hK : IsCompact (f₁ '' S0) := S0_isCompact.image_of_continuousOn fun x hx =>
    (hS₁.smooth x hx).continuousAt.continuousWithinAt
  let G : GermData :=
    { K := f₁ '' S0
      W := T.W
      Ψ0 := Ψs f₂ N₂ T
      H := Hs h T
      Kcpt := hK
      Ksymm := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, S0_neg hx, hS₁.odd x hx⟩
      Ksph := by rintro _ ⟨x, hx, rfl⟩; exact hS₁.sphere x hx
      Wopen := T.openImg
      KW := by rintro _ ⟨x, hx, rfl⟩; exact T.core_mem hS₁ hx
      Wsymm := fun y hy => T.neg_mem hS₁ hy
      Ψsmooth := fun y hy => Ψs_smooth hS₂ T hy
      Ψodd := fun y hy => Ψs_odd hS₁ hS₂ T hy
      Ψnrm := fun y hy => Ψs_nrm hS₁ hS₂ T hy
      Hsmooth := fun y hy => Hs_smooth T hh hpos hy
      Heven := fun y hy => Hs_even hS₁ T heven hy
      Hpos := by
        rintro _ ⟨x, hx, rfl⟩; rw [Hs_core hS₁ T hx]; exact inv_pos.2 (hpos x hx)
      match' := by
        rintro _ ⟨x, hx, rfl⟩
        exact Ψs_match hS₁ hS₂ T hd₁ hform hnorm hpos hx
      kappa := by rintro _ ⟨x, hx, rfl⟩ t; exact Ψs_kappa hS₁ hS₂ T hd₁ hsame hx t }
  obtain ⟨Ψ, V, hV, hKV, hVs, hcore, hprop⟩ := germ_theorem G
  refine ⟨Ψ, V, hV, hKV, hVs, fun x hx => ?_, hprop⟩
  rw [hcore _ ⟨x, hx, rfl⟩]
  exact Ψs_core hS₁ hS₂ T hx

end

end SphereFlow

end

section
-- from Scratch/TOP2.lean

/-!
# Top level, part 2: reduction of the normal form to two statements

* `SphereExtension` (deep: Alexander's theorem + Eliashberg's uniqueness of tight balls):
  an equivariant sphere whose characteristic foliation matches that of the standard sphere `S0`
  (in the form required by the germ theorem `sphere_germ`) is the image of `S0` under an
  equivariant contactomorphism of `S³`.
* `ConjugateSphere K`: `K` lies on such a sphere as the image of the standard circle `K₀`.

We also check that the standard sphere data `(id, e₃)` satisfies the hypotheses of the germ
theorem (so the interface is not vacuous).
-/

open BirkhoffGlobalSection Set
open scoped ContDiff

namespace TopLevel

open SphereFlow

lemma ssurf₀ : SSurf f₀ N₀ where
  smooth _ _ := contDiffAt_id
  nsmooth _ _ := contDiffAt_const
  sphere x hx := S0_sphere hx
  inj := injOn_id _
  perp x hx := by simp [f₀, N₀, phaseDot, dB, hx.2]
  odd _ _ := rfl
  neven _ _ := rfl

lemma decomp {x : Phase} (hx : x ∈ S0) (v : Phase) :
    v = phaseDot x v • x + v 3 • dB + (v - phaseDot x v • x - v 3 • dB) ∧
      phaseDot x (v - phaseDot x v • x - v 3 • dB) = 0 ∧ (v - phaseDot x v • x - v 3 • dB) 3 = 0 := by
  have h1 : phaseDot x x = 1 := hx.1
  have h3 : x 3 = 0 := hx.2
  refine ⟨by abel, ?_, by simp [dB, h3]⟩
  have : phaseDot x (v - phaseDot x v • x - v 3 • dB) =
      phaseDot x v - phaseDot x v * phaseDot x x - v 3 * x 3 := by
    simp only [phaseDot, dB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; simp; ring
  rw [this, h1, h3]; ring

lemma dTS₀ {x : Phase} (hx : x ∈ S0) : fderiv ℝ (TS f₀ N₀) x = ContinuousLinearMap.id ℝ Phase := by
  ext1 v
  obtain ⟨hv, hw1, hw2⟩ := decomp hx v
  rw [ContinuousLinearMap.id_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, TS_d_radial ssurf₀ hx, TS_d_N ssurf₀ hx,
    TS_d_tangent ssurf₀ hx hw1 hw2]
  simp only [f₀, N₀, fderiv_id, ContinuousLinearMap.id_apply, id]
  conv_rhs => rw [hv]

lemma detL_id : detL (ContinuousLinearMap.id ℝ Phase) = 1 := by
  simp [detL, det4]

lemma detL_TS₀ {x : Phase} (hx : x ∈ S0) : detL (fderiv ℝ (TS f₀ N₀) x) = 1 := by
  rw [dTS₀ hx, detL_id]

/-- The germ theorem applies to admissible data (non-vacuity of the interface). -/
theorem germ_of_admissible {f N : Phase → Phase} (hA : Admissible f N) :
    ∃ Ψ : Phase → Phase, ∃ V : Set Phase, IsOpen V ∧ f₀ '' S0 ⊆ V ∧ (∀ y ∈ V, -y ∈ V) ∧
      (∀ x ∈ S0, Ψ (f₀ x) = f x) ∧
      ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
        Ψ (-y) = -Ψ y ∧ ∃ a : ℝ, 0 < a ∧ ∀ v : Phase, phaseDot y v = 0 →
          phaseRadialContact (Ψ y) (fderiv ℝ Ψ y v) = a * phaseRadialContact y v := by
  obtain ⟨h, hh, hpos, heven, hform, hnorm⟩ := hA.form
  exact sphere_germ ssurf₀ hA.surf (fun x hx => by rw [detL_TS₀ hx]; norm_num)
    (fun x hx => by rw [detL_TS₀ hx, one_mul]; exact hA.det x hx) hh hpos heven hform hnorm

end TopLevel

end

end BirkhoffGlobalSection

open BirkhoffGlobalSection in
open scoped ContDiff in
theorem solution (f N : Phase → Phase) (hA : TopLevel.Admissible f N) :
    ∃ Ψ : Phase → Phase, ∃ V : Set Phase, IsOpen V ∧ SphereFlow.S0 ⊆ V ∧ (∀ y ∈ V, -y ∈ V) ∧
      (∀ x ∈ SphereFlow.S0, Ψ x = f x) ∧
      ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
        Ψ (-y) = -Ψ y ∧ TopLevel.IsContactAt Ψ y := by
  obtain ⟨Ψ, V, hV, hS, hsymm, hf, hp⟩ := TopLevel.germ_of_admissible hA
  exact ⟨Ψ, V, hV, fun x hx => hS ⟨x, hx, rfl⟩, hsymm, hf, hp⟩
