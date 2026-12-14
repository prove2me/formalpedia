-- Prove2me | solution 1 for PerishableInventory.count_rule_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:55.953857+00:00
-- url     : https://prove2.me/submissions/8c3d14b3-e435-4cec-bccd-bbb622c17a04

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

set_option linter.unusedSectionVars false

/-! Prove2Me item `PerishableInventory.count_rule_cutoffs`.
The score `L_x(r) = g(r) + w E(r - T_x)⁺` is midpoint convex in `r` (helpers copied from the
verified proof of `onhand_count_savings`, prefix `p5y_` renamed `rb_`). The preset levels are
equally spaced, so each level is the midpoint of its neighbours and the score differences
increase with the index; the improving sets are then nested. The last claim is elementary. -/

lemma rb_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma rb_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (rb_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

lemma rb_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

lemma rb_mis_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun s => mismatch μ h p s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mismatch
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((rb_int_mis μ hint h p x).const_mul a)
      ((rb_int_mis μ hint h p y).const_mul b)]
  refine integral_mono (rb_int_mis μ hint h p _)
    (((rb_int_mis μ hint h p x).const_mul a).add ((rb_int_mis μ hint h p y).const_mul b))
    (fun ξ => ?_)
  have e1 : max 0 (a * x + b * y - ξ) ≤ a * max 0 (x - ξ) + b * max 0 (y - ξ) := by
    have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - ξ)) ha
    have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - ξ)) hb
    have k3 := mul_nonneg ha (le_max_left 0 (x - ξ))
    have k4 := mul_nonneg hb (le_max_left 0 (y - ξ))
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact max_le (by linarith) (by nlinarith)
  have e2 : max 0 (ξ - (a * x + b * y)) ≤ a * max 0 (ξ - x) + b * max 0 (ξ - y) := by
    have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (ξ - x)) ha
    have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (ξ - y)) hb
    have k3 := mul_nonneg ha (le_max_left 0 (ξ - x))
    have k4 := mul_nonneg hb (le_max_left 0 (ξ - y))
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact max_le (by linarith) (by nlinarith)
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  simp only
  nlinarith

section score
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)

lemma rb_T_meas (x : ℝ) :
    Measurable (fun ω => S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)) :=
  (rb_D_meas S _).add (measurable_const.max
    (Finset.measurable_sum _ (fun j _ => rb_D_meas S j)))

lemma rb_T_nonneg (hμ : μ (Set.Iio 0) = 0) (x : ℝ) :
    ∀ᵐ ω ∂S.P, 0 ≤ S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω) := by
  filter_upwards [rb_demand_nonneg hμ S] with ω hω
  have h1 : 0 ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω := Finset.sum_nonneg (fun j _ => hω j)
  have h2 := le_max_right x (∑ j ∈ Finset.range (m - 1), S.D j ω)
  linarith [hω (m - 1)]

lemma rb_int (hμ : μ (Set.Iio 0) = 0) (x r : ℝ) :
    Integrable (fun ω => max 0 (r - (S.D (m - 1) ω +
      max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))) S.P := by
  refine Integrable.of_bound (C := max 0 r)
    ((measurable_const.max (measurable_const.sub (rb_T_meas S m x))).aestronglyMeasurable) ?_
  filter_upwards [rb_T_nonneg S m hμ x] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le_max le_rfl (by linarith)

/-- Midpoint convexity of the score in the target. -/
lemma rb_L_mid (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (h p w : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (x r d : ℝ) :
    onHandScore S m h p w x (r + d) - onHandScore S m h p w x r ≤
      onHandScore S m h p w x (r + d + d) - onHandScore S m h p w x (r + d) := by
  unfold onHandScore
  have hg := (rb_mis_convex μ hint h p hh hp).2 (Set.mem_univ r) (Set.mem_univ (r + d + d))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hg
  have e : 1 / 2 * r + 1 / 2 * (r + d + d) = r + d := by ring
  rw [e] at hg
  have key : 2 * ∫ ω, max 0 (r + d - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1),
        S.D j ω))) ∂S.P ≤
      ∫ ω, max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P +
      ∫ ω, max 0 (r + d + d - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1),
        S.D j ω))) ∂S.P := by
    rw [← integral_const_mul, ← integral_add (rb_int S m hμ x r) (rb_int S m hμ x _)]
    refine integral_mono ((rb_int S m hμ x _).const_mul 2)
      ((rb_int S m hμ x r).add (rb_int S m hμ x _)) (fun ω => ?_)
    simp only
    set t := S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)
    simp only [max_def]
    split_ifs <;> linarith
  have := mul_le_mul_of_nonneg_left key hw
  nlinarith

end score

lemma rb_level_succ (s Δ : ℝ) (K i : ℕ) :
    countLevel s Δ K (i + 1) = countLevel s Δ K i + 2 * Δ / (2 * (K : ℝ) - 1) := by
  unfold countLevel; push_cast; ring

/-- Iterated monotonicity of score differences in the index. -/
lemma rb_diff_mono (d : ℕ → ℝ) (hd : ∀ i, 1 ≤ i → d i ≤ d (i + 1)) :
    ∀ i i', 1 ≤ i' → i' ≤ i → d i' ≤ d i := by
  intro i i' hi' hii
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hii
  induction k with
  | zero => simp
  | succ k ih =>
    have := hd (i' + k) (by omega)
    rw [← add_assoc]
    exact (ih (by omega)).trans this


theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s Δ : ℝ) (hΔ : 0 ≤ Δ) (K : ℕ) (hK : 1 ≤ K) :
    (∀ x, 0 ≤ x → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ K - 1 →
      onHandScore S m h p w x (countLevel s Δ K i) - onHandScore S m h p w x (countLevel s Δ K (i - 1))
        ≤ onHandScore S m h p w x (countLevel s Δ K j) -
          onHandScore S m h p w x (countLevel s Δ K (j - 1))) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ K - 1 →
      {x : ℝ | 0 ≤ x ∧ onHandScore S m h p w x (countLevel s Δ K j) <
          onHandScore S m h p w x (countLevel s Δ K (j - 1))} ⊆
        {x : ℝ | 0 ≤ x ∧ onHandScore S m h p w x (countLevel s Δ K i) <
          onHandScore S m h p w x (countLevel s Δ K (i - 1))}) ∧
    (∀ x x' : ℝ, 0 ≤ x → x < x' → countRule S m h p w s Δ 2 x = s →
      countRule S m h p w s Δ 2 x' = s + 2 * Δ / 3 → x' - x < 2 * Δ / 3 →
      x' < s + 2 * Δ / 3 →
      max 0 (s - x) < max 0 (s + 2 * Δ / 3 - x')) := by
  -- the score differences increase with the index
  have hdiff : ∀ x : ℝ, ∀ i j : ℕ, 1 ≤ i → i ≤ j →
      onHandScore S m h p w x (countLevel s Δ K i) -
          onHandScore S m h p w x (countLevel s Δ K (i - 1))
        ≤ onHandScore S m h p w x (countLevel s Δ K j) -
          onHandScore S m h p w x (countLevel s Δ K (j - 1)) := by
    intro x i j hi hij
    refine rb_diff_mono (fun i => onHandScore S m h p w x (countLevel s Δ K i) -
      onHandScore S m h p w x (countLevel s Δ K (i - 1))) (fun i hi => ?_) j i hi hij
    show _ ≤ onHandScore S m h p w x (countLevel s Δ K (i + 1)) -
      onHandScore S m h p w x (countLevel s Δ K (i + 1 - 1))
    have e1 : countLevel s Δ K i =
        countLevel s Δ K (i - 1) + 2 * Δ / (2 * (K : ℝ) - 1) := by
      rw [← rb_level_succ, Nat.sub_add_cancel hi]
    have e2 : countLevel s Δ K (i + 1) = countLevel s Δ K (i - 1) +
        2 * Δ / (2 * (K : ℝ) - 1) + 2 * Δ / (2 * (K : ℝ) - 1) := by
      rw [rb_level_succ, e1]
    rw [show i + 1 - 1 = i by omega, e2, e1]
    exact rb_L_mid S m hμ hint h p w hh.le hp.le hw x _ _
  refine ⟨fun x _ i j hi hij _ => hdiff x i j hi hij, ?_, ?_⟩
  · intro i j hi hij _ x hx
    obtain ⟨hx0, hlt⟩ := hx
    refine ⟨hx0, ?_⟩
    have := hdiff x i j hi hij
    linarith
  · intro x x' _ _ _ _ h1 h2
    have hpos : 0 < s + 2 * Δ / 3 - x' := by linarith
    rw [max_eq_right hpos.le]
    exact max_lt hpos (by linarith)
