-- Prove2me | solution 1 for ShorNonsmooth.Stochastic.stochastic_subgradient_converges_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:35:40.61684+00:00
-- url     : https://prove2.me/submissions/659168e9-d6f6-4f71-a8d1-9e0a6bc6fa30

import Mathlib
import Definitions.hex_c3.hex_26.Def_ShorNonsmooth_Stochastic_StochasticSubgradientMethod
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace ShorSSGWork

variable {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- partial sums of squared steps -/
noncomputable def Ssum (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, h j (x j ω) ^ 2

theorem Ssum_succ (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    Ssum h x (k+1) ω = Ssum h x k ω + h k (x k ω) ^ 2 := by
  simp [Ssum, Finset.sum_range_succ]

theorem Ssum_nonneg (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) : 0 ≤ Ssum h x k ω :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem Ssum_meas (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hxm : ∀ k, Measurable[ℱ k] (x k)) (k : ℕ) :
    Measurable[ℱ k] (Ssum h x (k+1)) := by
  unfold Ssum
  refine Finset.measurable_sum _ (fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact ((hh_meas j).comp ((hxm j).mono (ℱ.mono hjk) le_rfl)).pow_const 2

theorem norm_sub_sq_le (a b : EuclideanSpace ℝ (Fin n)) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_sub_le a b
  have h2 := norm_nonneg (a - b)
  nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

theorem Q_int (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ k ω, x (k+1) ω = x k ω - h k (x k ω) • G k ω)
    (hxm : ∀ k, Measurable[ℱ k] (x k))
    (hG_sq_int : ∀ k, Integrable (fun ω => ‖G k ω‖ ^ 2) μ)
    (xs : EuclideanSpace ℝ (Fin n)) (C : ℝ) (hC : 0 ≤ C) :
    ∀ k, Integrable (fun ω => if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) μ := by
  have hxm0 : ∀ k, Measurable (x k) := fun k => (hxm k).mono (ℱ.le k) le_rfl
  intro k
  induction k with
  | zero =>
    have : (fun ω => if Ssum h x 0 ω ≤ C then ‖x 0 ω - xs‖ ^ 2 else 0) = fun _ => ‖x₀ - xs‖ ^ 2 := by
      funext ω; simp [Ssum, hC, hx0]
    rw [this]; exact integrable_const _
  | succ k ih =>
    have hmeasS : Measurable (Ssum h x (k+1)) :=
      (Ssum_meas ℱ h hh_meas x hxm k).mono (ℱ.le k) le_rfl
    have hmeas : Measurable (fun ω => if Ssum h x (k+1) ω ≤ C then ‖x (k+1) ω - xs‖ ^ 2 else 0) :=
      Measurable.ite (measurableSet_le hmeasS measurable_const)
        (((hxm0 (k+1)).sub measurable_const).norm.pow_const 2) measurable_const
    refine Integrable.mono' ((ih.const_mul 2).add ((hG_sq_int k).const_mul (2 * C)))
      hmeas.aestronglyMeasurable (Eventually.of_forall (fun ω => ?_))
    have hS := Ssum_succ h x k ω
    have hS0 := Ssum_nonneg h x k ω
    show ‖(if Ssum h x (k+1) ω ≤ C then ‖x (k+1) ω - xs‖ ^ 2 else 0)‖ ≤
      2 * (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) + 2 * C * ‖G k ω‖ ^ 2
    by_cases h1 : Ssum h x (k+1) ω ≤ C
    · have h2 : Ssum h x k ω ≤ C := by linarith [sq_nonneg (h k (x k ω))]
      rw [if_pos h1, if_pos h2]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have e : x (k+1) ω - xs = (x k ω - xs) - h k (x k ω) • G k ω := by rw [hx]; abel
      rw [e]
      refine (norm_sub_sq_le _ _).trans ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hH : h k (x k ω) ^ 2 ≤ C := by linarith
      nlinarith [sq_nonneg ‖G k ω‖, mul_le_mul_of_nonneg_right hH (sq_nonneg ‖G k ω‖)]
    · rw [if_neg h1, norm_zero]
      have : 0 ≤ (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) := by
        split_ifs <;> positivity
      positivity


theorem Ssum_meas' (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hxm : ∀ k, Measurable[ℱ k] (x k)) (k K : ℕ)
    (hk : k ≤ K + 1) : Measurable[ℱ K] (Ssum h x k) := by
  unfold Ssum
  refine Finset.measurable_sum _ (fun j hj => ?_)
  have hjk : j ≤ K := by have := Finset.mem_range.mp hj; omega
  exact ((hh_meas j).comp ((hxm j).mono (ℱ.mono hjk) le_rfl)).pow_const 2

/-- truncated drift term -/
noncomputable def dfun (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) : ℝ :=
  min (max (h k (x k ω) * ⟪x k ω - xs, (μ[G k | ℱ k]) ω⟫_ℝ) 0) 1

theorem dfun_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    0 ≤ dfun μ ℱ h G x xs k ω := by
  unfold dfun; exact le_min (le_max_right _ _) zero_le_one

theorem dfun_le_one (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    dfun μ ℱ h G x xs k ω ≤ 1 := by
  unfold dfun; exact min_le_right _ _

theorem dfun_meas (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hxm : ∀ k, Measurable[ℱ k] (x k))
    (xs : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measurable[ℱ k] (dfun μ ℱ h G x xs k) := by
  unfold dfun
  have h1 : Measurable[ℱ k] (fun ω => h k (x k ω)) := (hh_meas k).comp (hxm k)
  have h2 : Measurable[ℱ k] (μ[G k | ℱ k]) := stronglyMeasurable_condExp.measurable
  have h3 : Measurable[ℱ k] (fun ω => ⟪x k ω - xs, (μ[G k | ℱ k]) ω⟫_ℝ) :=
    ((hxm k).sub measurable_const).inner h2
  exact ((h1.mul h3).max measurable_const).min measurable_const

theorem Dsum_meas (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hxm : ∀ k, Measurable[ℱ k] (x k))
    (xs : EuclideanSpace ℝ (Fin n)) (k K : ℕ) (hk : k ≤ K + 1) :
    Measurable[ℱ K] (fun ω => ∑ j ∈ Finset.range k, dfun μ ℱ h G x xs j ω) := by
  refine Finset.measurable_sum _ (fun j hj => ?_)
  have hjk : j ≤ K := by have := Finset.mem_range.mp hj; omega
  exact (dfun_meas μ ℱ h hh_meas G x hxm xs j).mono (ℱ.mono hjk) le_rfl

/-- the localized Robbins–Siegmund process -/
noncomputable def Mfun (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)) (c C : ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  if Ssum h x (k+1) ω ≤ C then
    ‖x k ω - xs‖ ^ 2 + 2 * ∑ j ∈ Finset.range k, dfun μ ℱ h G x xs j ω + c * (C - Ssum h x k ω)
  else 0

theorem Mfun_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)) (c C : ℝ)
    (hc : 0 ≤ c) (k : ℕ) (ω : Ω) : 0 ≤ Mfun μ ℱ h G x xs c C k ω := by
  unfold Mfun
  split_ifs with h1
  · have := Ssum_succ h x k ω
    have h2 : Ssum h x k ω ≤ C := by linarith [sq_nonneg (h k (x k ω))]
    have h3 : 0 ≤ ∑ j ∈ Finset.range k, dfun μ ℱ h G x xs j ω :=
      Finset.sum_nonneg (fun j _ => dfun_nonneg μ ℱ h G x xs j ω)
    have h4 : 0 ≤ c * (C - Ssum h x k ω) := mul_nonneg hc (by linarith)
    positivity
  · exact le_rfl

theorem Mfun_meas (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hxm : ∀ k, Measurable[ℱ k] (x k))
    (xs : EuclideanSpace ℝ (Fin n)) (c C : ℝ) (k : ℕ) :
    Measurable[ℱ k] (Mfun μ ℱ h G x xs c C k) := by
  unfold Mfun
  refine Measurable.ite (measurableSet_le (Ssum_meas' ℱ h hh_meas x hxm (k+1) k le_rfl)
    measurable_const) ?_ measurable_const
  have e1 : Measurable[ℱ k] (fun ω => ‖x k ω - xs‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp ((hxm k).sub measurable_const)
  have e2 := Dsum_meas μ ℱ h hh_meas G x hxm xs k k (by omega)
  have e3 := Ssum_meas' ℱ h hh_meas x hxm k k (by omega)
  exact (e1.add (e2.const_mul 2)).add ((e3.const_sub C).const_mul c)

theorem Mfun_int (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ k ω, x (k+1) ω = x k ω - h k (x k ω) • G k ω)
    (hxm : ∀ k, Measurable[ℱ k] (x k))
    (hG_sq_int : ∀ k, Integrable (fun ω => ‖G k ω‖ ^ 2) μ)
    (xs : EuclideanSpace ℝ (Fin n)) (c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (k : ℕ) :
    Integrable (Mfun μ ℱ h G x xs c C k) μ := by
  have hQ := Q_int μ ℱ h hh_meas G x x₀ hx0 hx hxm hG_sq_int xs C hC k
  refine Integrable.mono' (hQ.add (integrable_const (2 * (k : ℝ) + c * C)))
    ((Mfun_meas μ ℱ h hh_meas G x hxm xs c C k).mono (ℱ.le k) le_rfl).aestronglyMeasurable
    (Eventually.of_forall (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Mfun_nonneg μ ℱ h G x xs c C hc k ω)]
  show Mfun μ ℱ h G x xs c C k ω ≤
    (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) + (2 * (k : ℝ) + c * C)
  unfold Mfun
  have hS0 := Ssum_nonneg h x k ω
  by_cases h1 : Ssum h x (k+1) ω ≤ C
  · have := Ssum_succ h x k ω
    have h2 : Ssum h x k ω ≤ C := by linarith [sq_nonneg (h k (x k ω))]
    rw [if_pos h1, if_pos h2]
    have h3 : ∑ j ∈ Finset.range k, dfun μ ℱ h G x xs j ω ≤ k := by
      have := Finset.sum_le_sum (s := Finset.range k)
        (fun j _ => dfun_le_one μ ℱ h G x xs j ω)
      simpa using this
    have h4 : c * (C - Ssum h x k ω) ≤ c * C := mul_le_mul_of_nonneg_left (by linarith) hc
    linarith
  · rw [if_neg h1]
    have : 0 ≤ (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) := by split_ifs <;> positivity
    have : 0 ≤ c * C := mul_nonneg hc hC
    positivity


theorem M_step (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : EuclideanSpace ℝ (Fin n)) (hmin : ∀ y, f xs ≤ f y)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ k ω, x (k+1) ω = x k ω - h k (x k ω) • G k ω)
    (hxm : ∀ k, Measurable[ℱ k] (x k)) (c : ℝ) (hc : 0 ≤ c)
    (hG_int : ∀ k, Integrable (G k) μ)
    (hG_sq_int : ∀ k, Integrable (fun ω => ‖G k ω‖ ^ 2) μ)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (hG_mean : ∀ᵐ ω ∂μ, ShorNonsmooth.AlmostDiff.IsSubgradient f (x k ω) ((μ[G k | ℱ k]) ω))
    (hG_sq : ∀ᵐ ω ∂μ, (μ[fun ω' => ‖G k ω'‖ ^ 2 | ℱ k]) ω ≤ c)
    (hh_pos : ∀ᵐ ω ∂μ, 0 < h k (x k ω)) :
    μ[Mfun μ ℱ h G x xs c C (k+1) | ℱ k] ≤ᵐ[μ] Mfun μ ℱ h G x xs c C k := by
  have hFk : (ℱ k : MeasurableSpace Ω) ≤ m0 := ℱ.le k
  have hxk : Measurable[ℱ k] (x k) := hxm k
  have hxk0 : Measurable (x k) := (hxm k).mono hFk le_rfl
  have hH : Measurable[ℱ k] (fun ω => h k (x k ω)) := (hh_meas k).comp hxk
  have hSm : Measurable[ℱ k] (Ssum h x (k+1)) := Ssum_meas' ℱ h hh_meas x hxm (k+1) k le_rfl
  have hB : MeasurableSet[ℱ k] {ω | Ssum h x (k+1) ω ≤ C} := measurableSet_le hSm measurable_const
  have hQk := Q_int μ ℱ h hh_meas G x x₀ hx0 hx hxm hG_sq_int xs C hC k
  have hQ1 := Q_int μ ℱ h hh_meas G x x₀ hx0 hx hxm hG_sq_int xs C hC (k+1)
  -- the pieces
  set a1 : Ω → ℝ := fun ω => if Ssum h x (k+1) ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0 with ha1_def
  set w : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω => if Ssum h x (k+1) ω ≤ C then (2 * h k (x k ω)) • (x k ω - xs) else 0 with hw_def
  set a2 : Ω → ℝ := fun ω => ⟪w ω, G k ω⟫_ℝ with ha2_def
  set e : Ω → ℝ := fun ω => if Ssum h x (k+1) ω ≤ C then h k (x k ω) ^ 2 else 0 with he_def
  set a3 : Ω → ℝ := e * fun ω => ‖G k ω‖ ^ 2 with ha3_def
  set Q1 : Ω → ℝ := fun ω => if Ssum h x (k+1) ω ≤ C then ‖x (k+1) ω - xs‖ ^ 2 else 0
    with hQ1_def
  have ha1m : Measurable[ℱ k] a1 :=
    Measurable.ite hB ((continuous_norm.pow 2).measurable.comp (hxk.sub measurable_const))
      measurable_const
  have hwm : Measurable[ℱ k] w :=
    Measurable.ite hB ((hH.const_mul 2).smul (hxk.sub measurable_const)) measurable_const
  have hem : Measurable[ℱ k] e := Measurable.ite hB (hH.pow_const 2) measurable_const
  -- pointwise facts on B
  have hSk : ∀ ω, Ssum h x (k+1) ω ≤ C → Ssum h x k ω ≤ C ∧ h k (x k ω) ^ 2 ≤ C := by
    intro ω hω
    have := Ssum_succ h x k ω
    have := Ssum_nonneg h x k ω
    constructor <;> nlinarith [sq_nonneg (h k (x k ω))]
  have ha1 : Integrable a1 μ := by
    refine Integrable.mono' hQk (ha1m.mono hFk le_rfl).aestronglyMeasurable
      (Eventually.of_forall (fun ω => ?_))
    simp only [ha1_def]
    by_cases h1 : Ssum h x (k+1) ω ≤ C
    · rw [if_pos h1, if_pos (hSk ω h1).1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rw [if_neg h1, norm_zero]; split_ifs <;> positivity
  have ha2 : Integrable a2 μ := by
    refine Integrable.mono' ((hQk.const_mul (4 * C)).add (hG_sq_int k))
      (((hwm.mono hFk le_rfl).aestronglyMeasurable).inner (hG_int k).aestronglyMeasurable)
      (Eventually.of_forall (fun ω => ?_))
    simp only [ha2_def, hw_def]
    have hin := abs_real_inner_le_norm (w ω) (G k ω)
    rw [Real.norm_eq_abs]
    refine hin.trans ?_
    have hwle : ‖w ω‖ ^ 2 ≤ 4 * C * (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) := by
      simp only [hw_def]
      by_cases h1 : Ssum h x (k+1) ω ≤ C
      · rw [if_pos h1, if_pos (hSk ω h1).1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have := (hSk ω h1).2
        nlinarith [sq_nonneg ‖x k ω - xs‖, mul_le_mul_of_nonneg_right this (sq_nonneg ‖x k ω - xs‖)]
      · rw [if_neg h1, norm_zero]
        have : 0 ≤ (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) := by
          split_ifs <;> positivity
        have : 0 ≤ 4 * C * (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0) := by positivity
        simpa using this
    show ‖w ω‖ * ‖G k ω‖ ≤ 4 * C * (if Ssum h x k ω ≤ C then ‖x k ω - xs‖ ^ 2 else 0)
      + ‖G k ω‖ ^ 2
    nlinarith [sq_nonneg (‖w ω‖ - ‖G k ω‖), norm_nonneg (w ω), norm_nonneg (G k ω)]
  have ha3 : Integrable a3 μ := by
    have := (hG_sq_int k).bdd_mul (c := C) (hem.mono hFk le_rfl).aestronglyMeasurable
      (Eventually.of_forall (fun ω => ?_))
    · exact this
    simp only [he_def]
    split_ifs with h1
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hSk ω h1).2
    · simpa using hC
  -- decomposition
  have hdecomp : Q1 = a1 - a2 + a3 := by
    funext ω
    simp only [hQ1_def, ha1_def, ha2_def, hw_def, ha3_def, he_def, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply]
    by_cases h1 : Ssum h x (k+1) ω ≤ C
    · rw [if_pos h1, if_pos h1, if_pos h1, if_pos h1]
      have e1 : x (k+1) ω - xs = (x k ω - xs) - h k (x k ω) • G k ω := by rw [hx]; abel
      rw [e1, norm_sub_sq_real, inner_smul_right, real_inner_smul_left, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    · rw [if_neg h1, if_neg h1, if_neg h1, if_neg h1]; simp
  -- conditional expectation of Q1
  have hce2 : μ[a2 | ℱ k] =ᵐ[μ] fun ω => ⟪w ω, (μ[G k | ℱ k]) ω⟫_ℝ := by
    have hbil := condExp_bilin_of_aestronglyMeasurable_left
      (m := (ℱ k : MeasurableSpace Ω)) (mΩ := m0)
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) (G := ℝ)
      (isBoundedBilinearMap_inner.toContinuousLinearMap)
      hwm.aestronglyMeasurable ha2 (hG_int k)
    filter_upwards [hbil] with ω hω; exact hω
  have hce3 : μ[a3 | ℱ k] =ᵐ[μ] e * μ[fun ω => ‖G k ω‖ ^ 2 | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left hem.stronglyMeasurable ha3 (hG_sq_int k)
  have hce1 : μ[a1 | ℱ k] = a1 := condExp_of_stronglyMeasurable hFk ha1m.stronglyMeasurable ha1
  have hceQ : μ[Q1 | ℱ k] =ᵐ[μ]
      a1 - (fun ω => ⟪w ω, (μ[G k | ℱ k]) ω⟫_ℝ) + e * μ[fun ω => ‖G k ω‖ ^ 2 | ℱ k] := by
    rw [hdecomp]
    filter_upwards [condExp_add (ha1.sub ha2) ha3 (ℱ k), condExp_sub ha1 ha2 (ℱ k), hce2, hce3]
      with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, hce1, h3, h4]
    rfl
  -- the remainder
  set R : Ω → ℝ := fun ω => if Ssum h x (k+1) ω ≤ C then
      2 * ∑ j ∈ Finset.range (k+1), dfun μ ℱ h G x xs j ω + c * (C - Ssum h x (k+1) ω) else 0
    with hR_def
  have hRm : Measurable[ℱ k] R := by
    refine Measurable.ite hB ?_ measurable_const
    exact ((Dsum_meas μ ℱ h hh_meas G x hxm xs (k+1) k le_rfl).const_mul 2).add
      ((hSm.const_sub C).const_mul c)
  have hRint : Integrable R μ := by
    refine Integrable.mono' (integrable_const (2 * ((k:ℝ) + 1) + c * C))
      (hRm.mono hFk le_rfl).aestronglyMeasurable (Eventually.of_forall (fun ω => ?_))
    simp only [hR_def]
    have hS0 := Ssum_nonneg h x (k+1) ω
    have hD0 : 0 ≤ ∑ j ∈ Finset.range (k+1), dfun μ ℱ h G x xs j ω :=
      Finset.sum_nonneg (fun j _ => dfun_nonneg μ ℱ h G x xs j ω)
    have hD1 : ∑ j ∈ Finset.range (k+1), dfun μ ℱ h G x xs j ω ≤ (k:ℝ) + 1 := by
      have := Finset.sum_le_sum (s := Finset.range (k+1))
        (fun j _ => dfun_le_one μ ℱ h G x xs j ω)
      simpa using this
    split_ifs with h1
    · have h4 : c * (C - Ssum h x (k+1) ω) ≤ c * C := mul_le_mul_of_nonneg_left (by linarith) hc
      have h5 : 0 ≤ c * (C - Ssum h x (k+1) ω) := mul_nonneg hc (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    · simp only [norm_zero]; have := mul_nonneg hc hC; positivity
  have hMint1 := Mfun_int μ ℱ h hh_meas G x x₀ hx0 hx hxm hG_sq_int xs c C hc hC (k+1)
  have hMle : Mfun μ ℱ h G x xs c C (k+1) ≤ᵐ[μ] Q1 + R := by
    refine Eventually.of_forall (fun ω => ?_)
    simp only [Mfun, hQ1_def, hR_def, Pi.add_apply]
    have hS1 := Ssum_succ h x (k+1) ω
    have hS0 := Ssum_nonneg h x (k+1) ω
    have hD0 : 0 ≤ ∑ j ∈ Finset.range (k+1), dfun μ ℱ h G x xs j ω :=
      Finset.sum_nonneg (fun j _ => dfun_nonneg μ ℱ h G x xs j ω)
    by_cases h2 : Ssum h x (k+1+1) ω ≤ C
    · have h1 : Ssum h x (k+1) ω ≤ C := by nlinarith [sq_nonneg (h (k+1) (x (k+1) ω))]
      rw [if_pos h2, if_pos h1, if_pos h1]; linarith
    · rw [if_neg h2]
      by_cases h1 : Ssum h x (k+1) ω ≤ C
      · rw [if_pos h1, if_pos h1]
        have h5 : 0 ≤ c * (C - Ssum h x (k+1) ω) := mul_nonneg hc (by linarith)
        positivity
      · rw [if_neg h1, if_neg h1]; simp
  have hcR : μ[R | ℱ k] = R := condExp_of_stronglyMeasurable hFk hRm.stronglyMeasurable hRint
  filter_upwards [condExp_mono hMint1 (hQ1.add hRint) hMle, condExp_add hQ1 hRint (ℱ k), hceQ,
    hG_mean, hG_sq, hh_pos] with ω hω1 hω2 hω3 hω4 hω5 hω6
  refine hω1.trans ?_
  rw [hω2, Pi.add_apply, hω3, hcR]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, ha1_def, hw_def, he_def, hR_def, Mfun]
  by_cases h1 : Ssum h x (k+1) ω ≤ C
  · rw [if_pos h1, if_pos h1, if_pos h1, if_pos h1, if_pos h1]
    rw [real_inner_smul_left, Finset.sum_range_succ, Ssum_succ]
    have hsub : f (x k ω) - f xs ≤ ⟪x k ω - xs, (μ[G k | ℱ k]) ω⟫_ℝ := by
      have h1' := hω4 xs
      have h3 : ⟪x k ω - xs, (μ[G k | ℱ k]) ω⟫_ℝ = -⟪(μ[G k | ℱ k]) ω, xs - x k ω⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right]
        simp only [real_inner_comm]
        ring
      linarith
    have ht : 0 ≤ h k (x k ω) * ⟪x k ω - xs, (μ[G k | ℱ k]) ω⟫_ℝ :=
      mul_nonneg hω6.le (le_trans (by linarith [hmin (x k ω)]) hsub)
    have hd : dfun μ ℱ h G x xs k ω ≤ h k (x k ω) * ⟪x k ω - xs, (μ[G k | ℱ k]) ω⟫_ℝ := by
      unfold dfun; rw [max_eq_left ht]; exact min_le_left _ _
    have hq : h k (x k ω) ^ 2 * (μ[fun ω => ‖G k ω‖ ^ 2 | ℱ k]) ω ≤ h k (x k ω) ^ 2 * c :=
      mul_le_mul_of_nonneg_left hω5 (sq_nonneg _)
    nlinarith
  · rw [if_neg h1, if_neg h1, if_neg h1, if_neg h1, if_neg h1]; simp


theorem M_conv (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : EuclideanSpace ℝ (Fin n)) (hmin : ∀ y, f xs ≤ f y)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ k ω, x (k+1) ω = x k ω - h k (x k ω) • G k ω)
    (hxm : ∀ k, Measurable[ℱ k] (x k)) (c : ℝ) (hc : 0 ≤ c)
    (hG_int : ∀ k, Integrable (G k) μ)
    (hG_sq_int : ∀ k, Integrable (fun ω => ‖G k ω‖ ^ 2) μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hG_mean : ∀ k, ∀ᵐ ω ∂μ, ShorNonsmooth.AlmostDiff.IsSubgradient f (x k ω) ((μ[G k | ℱ k]) ω))
    (hG_sq : ∀ k, ∀ᵐ ω ∂μ, (μ[fun ω' => ‖G k ω'‖ ^ 2 | ℱ k]) ω ≤ c)
    (hh_pos : ∀ᵐ ω ∂μ, ∀ k, 0 < h k (x k ω)) :
    ∀ᵐ ω ∂μ, ∃ m, Tendsto (fun k => Mfun μ ℱ h G x xs c C k ω) atTop (𝓝 m) := by
  have hsup : Supermartingale (Mfun μ ℱ h G x xs c C) ℱ μ :=
    supermartingale_nat
      (fun k => (Mfun_meas μ ℱ h hh_meas G x hxm xs c C k).stronglyMeasurable)
      (fun k => Mfun_int μ ℱ h hh_meas G x x₀ hx0 hx hxm hG_sq_int xs c C hc hC k)
      (fun k => M_step μ ℱ f xs hmin h hh_meas G x x₀ hx0 hx hxm c hc hG_int hG_sq_int C hC k
        (hG_mean k) (hG_sq k) (hh_pos.mono fun ω hω => hω k))
  have hbdd : ∀ k, eLpNorm ((-Mfun μ ℱ h G x xs c C) k) 1 μ ≤
      ENNReal.ofReal (∫ ω, Mfun μ ℱ h G x xs c C 0 ω ∂μ) := by
    intro k
    have hint := Mfun_int μ ℱ h hh_meas G x x₀ hx0 hx hxm hG_sq_int xs c C hc hC k
    have hnn := Mfun_nonneg μ ℱ h G x xs c C hc k
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm]
    have e1 : ∫⁻ ω, ‖Mfun μ ℱ h G x xs c C k ω‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Mfun μ ℱ h G x xs c C k ω) ∂μ :=
      lintegral_congr (fun ω => Real.enorm_eq_ofReal (hnn ω))
    rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    apply ENNReal.ofReal_le_ofReal
    have := hsup.setIntegral_le (Nat.zero_le k) MeasurableSet.univ
    simpa using this
  have hconv := hsup.neg.exists_ae_tendsto_of_bdd hbdd
  filter_upwards [hconv] with ω ⟨m, hm⟩
  refine ⟨-m, ?_⟩
  have := hm.neg
  simpa using this

theorem core (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : EuclideanSpace ℝ (Fin n)) (hmin : ∀ y, f xs ≤ f y)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ k ω, x (k+1) ω = x k ω - h k (x k ω) • G k ω)
    (hxm : ∀ k, Measurable[ℱ k] (x k)) (c : ℝ)
    (hG_int : ∀ k, Integrable (G k) μ)
    (hG_sq_int : ∀ k, Integrable (fun ω => ‖G k ω‖ ^ 2) μ)
    (hG_mean : ∀ k, ∀ᵐ ω ∂μ, ShorNonsmooth.AlmostDiff.IsSubgradient f (x k ω) ((μ[G k | ℱ k]) ω))
    (hG_sq : ∀ k, ∀ᵐ ω ∂μ, (μ[fun ω' => ‖G k ω'‖ ^ 2 | ℱ k]) ω ≤ c)
    (hh_pos : ∀ᵐ ω ∂μ, ∀ k, 0 < h k (x k ω))
    (hh_sq : ∀ᵐ ω ∂μ, Summable (fun k => h k (x k ω) ^ 2)) :
    ∀ᵐ ω ∂μ, (∃ ℓ, Tendsto (fun k => ‖x k ω - xs‖ ^ 2) atTop (𝓝 ℓ)) ∧
      Summable (fun k => dfun μ ℱ h G x xs k ω) := by
  have hc : 0 ≤ c := by
    have h1 : ∀ᵐ ω ∂μ, 0 ≤ (μ[fun ω' => ‖G 0 ω'‖ ^ 2 | ℱ 0]) ω :=
      condExp_nonneg (Eventually.of_forall (fun ω => sq_nonneg _))
    obtain ⟨ω, h2, h3⟩ := (h1.and (hG_sq 0)).exists
    linarith
  have hall : ∀ᵐ ω ∂μ, ∀ C : ℕ, ∃ m,
      Tendsto (fun k => Mfun μ ℱ h G x xs c (C : ℝ) k ω) atTop (𝓝 m) :=
    ae_all_iff.mpr (fun C => M_conv μ ℱ f xs hmin h hh_meas G x x₀ hx0 hx hxm c hc hG_int
      hG_sq_int (C : ℝ) (Nat.cast_nonneg C) hG_mean hG_sq hh_pos)
  filter_upwards [hall, hh_sq] with ω hM hsq
  set T := ∑' k, h k (x k ω) ^ 2 with hT
  set C : ℕ := ⌈T⌉₊ with hC_def
  have hTC : T ≤ (C : ℝ) := Nat.le_ceil T
  obtain ⟨m, hm⟩ := hM C
  have hSle : ∀ k, Ssum h x k ω ≤ C := fun k =>
    (hsq.sum_le_tsum (Finset.range k) (fun i _ => sq_nonneg _)).trans hTC
  set D : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, dfun μ ℱ h G x xs j ω with hD_def
  have hMeq : ∀ k, Mfun μ ℱ h G x xs c C k ω =
      ‖x k ω - xs‖ ^ 2 + 2 * D k + c * (C - Ssum h x k ω) := by
    intro k; simp only [Mfun, if_pos (hSle (k+1)), hD_def]
  have hS : Tendsto (fun k => Ssum h x k ω) atTop (𝓝 T) := hsq.hasSum.tendsto_sum_nat
  have hYD : Tendsto (fun k => ‖x k ω - xs‖ ^ 2 + 2 * D k) atTop (𝓝 (m - c * (C - T))) := by
    have := hm.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hS) : Tendsto
      (fun k => c * ((C : ℝ) - Ssum h x k ω)) atTop (𝓝 (c * (C - T))))
    refine this.congr (fun k => ?_)
    rw [hMeq k]; ring
  have hDmono : Monotone D := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    simp only [hD_def, Finset.sum_range_succ]
    linarith [dfun_nonneg μ ℱ h G x xs k ω]
  obtain ⟨B, hB⟩ := hYD.bddAbove_range
  have hDB : ∀ k, D k ≤ B / 2 := by
    intro k
    have := hB ⟨k, rfl⟩
    have := sq_nonneg ‖x k ω - xs‖
    linarith
  have hDbdd : BddAbove (Set.range D) := ⟨B / 2, by rintro _ ⟨k, rfl⟩; exact hDB k⟩
  have hDconv := tendsto_atTop_ciSup hDmono hDbdd
  refine ⟨⟨m - c * (C - T) - 2 * ⨆ i, D i, ?_⟩, ?_⟩
  · have := hYD.sub (hDconv.const_mul 2)
    refine this.congr (fun k => ?_)
    ring
  · exact summable_of_sum_range_le (fun k => dfun_nonneg μ ℱ h G x xs k ω) hDB

open ShorNonsmooth.Stochastic in
theorem iter_meas {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hG_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (G k)) :
    ∀ k, Measurable[ℱ k] (stochIter h G x₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := iter_meas ℱ h hh_meas G x₀ hG_meas k
    have h1 : Measurable[ℱ (k+1)] (stochIter h G x₀ k) := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
    show Measurable[ℱ (k+1)] (fun ω => stochIter h G x₀ k ω - h k (stochIter h G x₀ k ω) • G k ω)
    exact h1.sub (((hh_meas k).comp h1).smul (hG_meas k).measurable)

theorem inner_ge_of_subgrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xstar g : EuclideanSpace ℝ (Fin n))
    (hg : ShorNonsmooth.AlmostDiff.IsSubgradient f x g) :
    f x - f xstar ≤ ⟪x - xstar, g⟫_ℝ := by
  have h1 := hg xstar
  have h3 : ⟪x - xstar, g⟫_ℝ = -⟪g, xstar - x⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    simp only [real_inner_comm]
    ring
  linarith

end ShorSSGWork

open ShorNonsmooth.Stochastic in
theorem solution {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (xstar : EuclideanSpace ℝ (Fin n)) (hmin : xstar ∈ ShorNonsmooth.SubgradMethod.MinSet f)
    (huniq : ∀ y ∈ ShorNonsmooth.SubgradMethod.MinSet f, y = xstar)
    (h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hh_meas : ∀ k, Measurable (h k))
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hG_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (G k))
    (hG_int : ∀ k, Integrable (G k) μ)
    (hG_sq_int : ∀ k, Integrable (fun ω => ‖G k ω‖ ^ 2) μ)
    (hG_mean : ∀ k, ∀ᵐ ω ∂μ, ShorNonsmooth.AlmostDiff.IsSubgradient f (stochIter h G x₀ k ω) ((μ[G k | ℱ k]) ω))
    (hG_sq : ∀ k, ∀ᵐ ω ∂μ, (μ[fun ω' => ‖G k ω'‖ ^ 2 | ℱ k]) ω ≤ c)
    (hh_pos : ∀ᵐ ω ∂μ, ∀ k, 0 < h k (stochIter h G x₀ k ω))
    (hh_div : ∀ᵐ ω ∂μ,
      Tendsto (fun N => ∑ k ∈ Finset.range N, h k (stochIter h G x₀ k ω)) atTop atTop)
    (hh_sq : ∀ᵐ ω ∂μ, Summable (fun k => h k (stochIter h G x₀ k ω) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => ‖stochIter h G x₀ k ω - xstar‖) atTop (𝓝 0) := by
  have hmin' : ∀ y, f xstar ≤ f y := hmin
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hcore := ShorSSGWork.core μ ℱ f xstar hmin' h hh_meas G (stochIter h G x₀) x₀
    (fun _ => rfl) (fun _ _ => rfl) (ShorSSGWork.iter_meas ℱ h hh_meas G x₀ hG_meas) c
    hG_int hG_sq_int hG_mean hG_sq hh_pos hh_sq
  filter_upwards [hcore, hh_pos, hh_div, ae_all_iff.mpr hG_mean] with ω ⟨⟨ℓ, hY⟩, hd⟩ hpos hdiv hsub
  set x := stochIter h G x₀ with hx_def
  have hℓ0 : 0 ≤ ℓ := ge_of_tendsto' hY (fun k => sq_nonneg _)
  have hℓ : ℓ = 0 := by
    by_contra hne
    have hℓp : 0 < ℓ := lt_of_le_of_ne hℓ0 (Ne.symm hne)
    set K : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ℓ / 2 ≤ ‖y - xstar‖ ^ 2 ∧ ‖y - xstar‖ ^ 2 ≤ 2 * ℓ} with hK_def
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => ‖y - xstar‖ ^ 2) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
    have hKcl : IsClosed K :=
      (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hKb : Bornology.IsBounded K := by
      refine (Metric.isBounded_closedBall (x := xstar) (r := 2 * ℓ + 1)).subset ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h2 := hy.2
      by_contra hc
      push Not at hc
      nlinarith [norm_nonneg (y - xstar)]
    have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKb
    have hev : ∀ᶠ k in atTop, ‖x k ω - xstar‖ ^ 2 ∈ Set.Icc (ℓ / 2) (2 * ℓ) :=
      hY (Icc_mem_nhds (by linarith) (by linarith))
    have hev2 : ∀ᶠ k in atTop, ShorSSGWork.dfun μ ℱ h G x xstar k ω < 1 :=
      hd.tendsto_atTop_zero.eventually_lt_const zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and hev2)
    have hne' : K.Nonempty := ⟨x N ω, (hN N le_rfl).1⟩
    obtain ⟨xm, hxmK, hxmmin⟩ := hKc.exists_isMinOn hne' hfc.continuousOn
    have hxm_ne : xm ≠ xstar := by
      intro heq
      have := hxmK.1
      rw [heq, sub_self, norm_zero] at this
      linarith
    have hδ : f xstar < f xm := by
      by_contra hle
      push Not at hle
      apply hxm_ne
      apply huniq
      intro y
      exact hle.trans (hmin' y)
    set δ := f xm - f xstar with hδ_def
    have hδp : 0 < δ := by linarith
    have hbound : ∀ k ≥ N, h k (x k ω) ≤ ShorSSGWork.dfun μ ℱ h G x xstar k ω / δ := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := hN k hk
      have hxK : x k ω ∈ K := hk1
      have hfx : f xm ≤ f (x k ω) := hxmmin hxK
      have hs := ShorSSGWork.inner_ge_of_subgrad f (x k ω) xstar _ (hsub k)
      have ht : h k (x k ω) * δ ≤ h k (x k ω) * ⟪x k ω - xstar, (μ[G k | ℱ k]) ω⟫_ℝ :=
        mul_le_mul_of_nonneg_left (by linarith) (hpos k).le
      have hd1 : ShorSSGWork.dfun μ ℱ h G x xstar k ω =
          max (h k (x k ω) * ⟪x k ω - xstar, (μ[G k | ℱ k]) ω⟫_ℝ) 0 := by
        unfold ShorSSGWork.dfun at hk2 ⊢
        rcases min_lt_iff.mp hk2 with h3 | h3
        · exact min_eq_left h3.le
        · exact absurd h3 (lt_irrefl _)
      rw [le_div_iff₀ hδp, hd1]
      exact ht.trans (le_max_left _ _)
    have hsum : Summable (fun k => h k (x k ω)) := by
      refine Summable.of_norm_bounded_eventually_nat (hd.div_const δ) ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [Real.norm_eq_abs, abs_of_pos (hpos k)]
      exact hbound k hk
    exact not_tendsto_atTop_of_tendsto_nhds hsum.hasSum.tendsto_sum_nat hdiv
  rw [hℓ] at hY
  have := (Real.continuous_sqrt.tendsto 0).comp hY
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
