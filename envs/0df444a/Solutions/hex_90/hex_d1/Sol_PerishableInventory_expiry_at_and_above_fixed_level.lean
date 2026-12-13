-- Prove2me | solution 1 for PerishableInventory.expiry_at_and_above_fixed_level
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:50:50.370023+00:00
-- url     : https://prove2.me/submissions/c6504bfd-45df-474b-aa67-387178b4467a

import Mathlib
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_97.hex_3d.Thm_PerishableInventory_stationary_window_expiry
import Theorems.hex_87.hex_56.Thm_PerishableInventory_reversed_store_joint_charge
import Theorems.hex_47.hex_77.Thm_PerishableInventory_reversed_store_expectations

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-! Lemma 2, eq. (5), of "A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory
Systems" (sketch). On a path with nonnegative demands, `stationary_window_expiry` gives the
hypotheses of the deterministic charge bound `reversed_store_joint_charge` (B.3), so the charged
sum is at most `E_0 + ⋯ + E_{L-1}`. Taking expectations, `reversed_store_expectations` evaluates
the left side as `k (H(s) P(Y_0 ≥ r) + H'(s) E min((Y_0 - s)⁺, r - s))` with `k = L - m + 1`, and
stationarity gives `E E_t = V` for every `t`, so the right side is `L V`. Dividing by `k` gives
eq. (5). -/

/-- Every bucket of the pre-order stock of a stationary policy is nonnegative
(downward induction on the bucket index, through the dynamics). -/
lemma l2_x_nonneg_aux {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    ∀ n k : ℕ, m ≤ k + 1 + n → ∀ t ω, 0 ≤ π.x t ω k := by
  intro n
  induction n with
  | zero =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    split_ifs with hk1
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih (k + 1) (by omega) _ _) (le_max_left _ _)
      · exact ih (k + 1) (by omega) _ _
    · exact le_rfl

lemma l2_postOrder_nonneg {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ)
    (ω : π.Ω) (k : ℕ) : 0 ≤ postOrder m (π.x t ω) (π.y t ω) k := by
  have hx : ∀ j, 0 ≤ π.x t ω j := fun j => l2_x_nonneg_aux π m j (by omega) t ω
  unfold postOrder
  split_ifs
  · exact add_nonneg (hx k) (le_max_left _ _)
  · exact hx k

/-- `0 ≤ E_t ≤ Y_t` on every path. -/
lemma l2_expiryAt_bounds {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m)
    (t : ℤ) (ω : π.Ω) : 0 ≤ π.expiryAt t ω ∧ π.expiryAt t ω ≤ π.stock t ω := by
  have hv := l2_postOrder_nonneg π t ω
  unfold StationaryPolicy.expiryAt StationaryPolicy.stock leftover
  constructor
  · exact le_min (hv 0) (le_max_left _ _)
  · refine (min_le_left _ _).trans ?_
    exact Finset.single_le_sum (f := fun j => postOrder m (π.x t ω) (π.y t ω) j)
      (fun j _ => hv j) (Finset.mem_range.2 (by omega))

lemma l2_measurable_postOrder (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.fst.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma l2_measurable_expFun (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => leftover (postOrder m z.1 z.2.1) z.2.2 0) := by
  unfold leftover
  exact (l2_measurable_postOrder m 0).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => l2_measurable_postOrder m j)).sub
      measurable_snd.snd))

lemma l2_measurable_expiryAt {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (π.expiryAt t) := by
  have hx : Measurable (π.x t) := (π.meas_x t).mono (π.𝓕.le t) le_rfl
  have hy : Measurable (π.y t) := (π.meas_y t).mono (π.𝓕.le t) le_rfl
  have hD : Measurable (π.D t) := (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  exact (l2_measurable_expFun m).comp (hx.prodMk (hy.prodMk hD))

/-- Stationarity: `E E_t = V` for every period `t`. -/
lemma l2_integral_expiryAt {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    ∫ ω, π.expiryAt t ω ∂π.P = π.meanExpiry := by
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hΦ : Measurable (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΦ0 : Measurable (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΨ : Measurable (fun z : ℤ → (ℕ → ℝ) × ℝ × ℝ =>
      leftover (postOrder m (z 0).1 (z 0).2.1) (z 0).2.2 0) :=
    (l2_measurable_expFun m).comp (measurable_pi_apply 0)
  have h1 : ∫ ω, π.expiryAt t ω ∂π.P = ∫ z, leftover (postOrder m (z 0).1 (z 0).2.1) (z 0).2.2 0
      ∂(π.P.map (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω))) := by
    rw [integral_map hΦ.aemeasurable hΨ.aestronglyMeasurable]
    simp only [zero_add]
    rfl
  rw [h1, π.stationary t, integral_map hΦ0.aemeasurable hΨ.aestronglyMeasurable]
  rfl

/-- Demands are nonnegative almost surely in every period. -/
lemma l2_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) {m : ℕ}
    (π : StationaryPolicy μ m) : ∀ᵐ ω ∂π.P, ∀ t : ℤ, 0 ≤ π.D t ω := by
  rw [ae_all_iff]
  intro t
  have hDm : Measurable (π.D t) := (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  have h1 : π.P (π.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := π.P) hDm (measurableSet_Iio (a := (0 : ℝ)))
    rw [π.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ π.D t ω} = π.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- Pathwise charge bound (B.3) on a path with nonnegative demands. -/
lemma l2_pathwise {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m) (L : ℕ)
    (hL : m ≤ L) (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (ω : π.Ω)
    (hω : ∀ t : ℤ, 0 ≤ π.D t ω) :
    ∑ t ∈ Finset.range L,
        (reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
            (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
          reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
            min (max 0 (π.stock (t : ℤ) ω - s)) (r - s))
      ≤ ∑ t ∈ Finset.range L, π.expiryAt (t : ℤ) ω := by
  have hwe := fun (t : ℤ) => stationary_window_expiry μ m hm π t ω (fun j _ => hω _)
  refine reversed_store_joint_charge m L hm hL (fun k => π.D (k : ℤ) ω)
    (fun t => π.stock (t : ℤ) ω) (fun t => π.expiryAt (t : ℤ) ω) s r (fun t => hω _)
    (fun t => (hwe t).1) hs hsr ?_
  intro i _
  have h2 := (hwe (i : ℤ)).2
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.cast_add]
  exact h2

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (L : ℕ) (hL : m ≤ L) (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => u) ∂π.P) / ((L - m + 1 : ℕ) : ℝ))
    (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ nvTarget μ h p) :
    H s * (π.P {ω | r ≤ π.stock 0 ω}).toReal +
        derivWithin H (Set.Ici s) s * (∫ ω, min (max 0 (π.stock 0 ω - s)) (r - s) ∂π.P)
      ≤ (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * π.meanExpiry := by
  obtain ⟨hFint, hFeq⟩ :=
    reversed_store_expectations μ hμ hint m hm h p hh hp π hY L hL H hH s r hs hsr hr
  have hEint : ∀ t : ℤ, Integrable (π.expiryAt t) π.P := by
    intro t
    refine Integrable.of_bound (l2_measurable_expiryAt π t).aestronglyMeasurable
      (nvTarget μ h p) (Eventually.of_forall (fun ω => ?_))
    have hb := l2_expiryAt_bounds hm π t ω
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hY t ω).2]
  have hle := integral_mono_ae hFint
    (integrable_finsetSum (Finset.range L) (fun t _ => hEint (t : ℤ)))
    ((l2_demand_nonneg hμ π).mono (fun ω hω => l2_pathwise hm π L hL s r hs hsr ω hω))
  rw [hFeq, integral_finsetSum (Finset.range L)
    (f := fun (t : ℕ) ω => π.expiryAt (t : ℤ) ω) (fun t _ => hEint (t : ℤ))] at hle
  simp only [l2_integral_expiryAt, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hk : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  linarith [hle]
