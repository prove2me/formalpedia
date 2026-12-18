-- Prove2me | solution 1 for Yao2026CycleCounts.lemma31_bound
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:09:25.287527+00:00
-- url     : https://prove2.me/submissions/54f8518e-2b5a-4b67-821c-0bf8f71c4d99

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

open Yao2026CycleCounts

open Finset Filter Topology

open scoped Real

private lemma rho_val {N : ℕ} [NeZero N] (x : ZMod N) :
    rho 0 x = min (N - x.val) x.val := by
  by_cases hx : x = 0
  · simp [hx, rho]
  have : NeZero x := ⟨hx⟩
  simp only [rho, zero_sub, sub_zero, ZMod.val_neg_of_ne_zero]

private lemma cos_rho {N : ℕ} [NeZero N] (k : ℕ) (x : ZMod N) :
    Real.cos (2 * π * k * (x.val : ℝ) / N) =
      Real.cos (2 * π * k * (rho 0 x : ℝ) / N) := by
  rw [rho_val]
  rcases le_total x.val (N - x.val) with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h, Nat.cast_sub x.val_lt.le]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show 2 * π * k * ((N : ℝ) - x.val) / N =
        k * (2 * π) - 2 * π * k * x.val / N by field_simp,
    Real.cos_nat_mul_two_pi_sub]

private lemma aN_radial {α : ℝ} (hα : 0 < α) {N : ℕ} [NeZero N] (m : ZMod N) :
    aN N α m = (N : ℝ) ^ (α - 1) *
      ∑ x : ZMod N, (rho 0 x : ℝ) ^ (-α) * Real.cos (2 * π * (rho 0 m : ℝ) / N * rho 0 x) := by
  rw [aN, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx, qN, rho, Real.zero_rpow (neg_ne_zero.mpr hα.ne')]
  rw [qN, if_neg hx, mul_assoc, cos_rho m.val x, mul_right_comm (2 * π) (m.val : ℝ),
    cos_rho (rho 0 x) m]
  congr 3
  ring

-- The two arcs have different lengths when the antipode occurs only once.
private lemma sum_rho (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ x : ZMod (n + 1), f (rho 0 x) =
      (∑ i ∈ range ((n + 1) / 2), f (i + 1)) + ∑ i ∈ range (n / 2), f (i + 1) := by
  have hs : ∑ x : ZMod (n + 1), f (rho 0 x) =
      ∑ i ∈ range (n + 1), f (min (n + 1 - i) i) := by
    refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun x _ => by rw [rho_val])
    exact fun i hi => ⟨(i : ZMod (n + 1)), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  rw [hs, sum_range_succ']
  simp only [Nat.min_zero, hf, add_zero]
  have split := sum_range_add (fun i => f (min (n + 1 - (i + 1)) (i + 1)))
    ((n + 1) / 2) (n / 2)
  rw [show (n + 1) / 2 + n / 2 = n by omega] at split
  rw [split]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    exact congrArg f (by omega)
  · rw [← sum_range_reflect (fun i => f (i + 1)) (n / 2)]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    exact congrArg f (by omega)

-- A phase-independent bound, including the zero frequency for sums of length at most N.
private lemma cos_block_bound (N r k : ℕ) (hN : 0 < N) (hr : 2 * r ≤ N) (hk : k ≤ N)
    (b : ℝ) :
    |∑ i ∈ range k, Real.cos (2 * π * r / N * i + b)| ≤ (N : ℝ) / (1 + r) := by
  by_cases hr0 : r = 0
  · rw [hr0, Nat.cast_zero, add_zero, div_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range k, (1 : ℝ) := sum_le_sum fun _ _ => Real.abs_cos_le_one _
      _ = (k : ℝ) := by simp
      _ ≤ N := by exact_mod_cast hk
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
  let θ := 2 * π * r / N
  have hs : (1 + (r : ℝ)) / N ≤ Real.sin (θ / 2) := by
    calc
      _ ≤ 2 * (r : ℝ) / N := div_le_div_of_nonneg_right (by linarith) hNr.le
      _ ≤ _ := by
        rw [show θ / 2 = π / 2 * (2 * (r : ℝ) / N) by dsimp [θ]; ring]
        exact Real.le_sin_mul (by positivity) ((div_le_one hNr).mpr (by exact_mod_cast hr))
  have hs0 : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (by positivity) hs
  rw [le_div_iff₀ (by positivity), ← div_le_one hNr, mul_div_assoc, mul_comm]
  refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hs0, ← abs_mul, Real.sin_mul_sum_cos, abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma weighted_block_bound (w u : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (M : ℕ) (t : ℝ) (hu : ∀ k ≤ M, |∑ i ∈ range k, u i| ≤ t) :
    |∑ i ∈ range M, w i * u i| ≤ w 0 * t := by
  have h := sum_range_by_parts w u M
  simp only [smul_eq_mul] at h
  rw [h]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ w (M - 1) * t + ∑ i ∈ range (M - 1), (w i - w (i + 1)) * t := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hw0 _)]
        exact mul_le_mul_of_nonneg_left (hu M le_rfl) (hw0 _)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        have hwi := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [abs_mul, abs_sub_comm, abs_of_nonneg hwi]
        have := mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (hu _ (by omega)) hwi
    _ = _ := by rw [← sum_mul, sum_range_sub']; ring

-- Weighted AM-GM gives the discrete derivative estimate even at x = 0.
private lemma power_step {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    (1 - α) * (x + 1) ^ (-α) ≤ (x + 1) ^ (1 - α) - x ^ (1 - α) := by
  have hy : 0 < x + 1 := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hα1.le) hα0.le
    hx hy.le (by ring)
  rw [Real.rpow_sub hy, Real.rpow_one, Real.rpow_neg hy.le, ← div_eq_mul_inv,
    le_sub_iff_add_le, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h]

private lemma cos_head_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) (k : ℕ) :
    |∑ i ∈ range k, ((i : ℝ) + 1) ^ (-α) * Real.cos (θ * i + θ)| ≤
      (k : ℝ) ^ (1 - α) / (1 - α) := by
  rw [le_div_iff₀ (sub_pos.mpr hα1), mul_comm]
  calc
    _ ≤ (1 - α) * ∑ i ∈ range k, ((i : ℝ) + 1) ^ (-α) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hα1.le)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((i : ℝ) + 1) ^ (-α))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ ≤ ∑ i ∈ range k, (((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α)) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [Nat.cast_add, Nat.cast_one]
      exact power_step hα0 hα1 (by positivity)
    _ = _ := by
      rw [sum_range_sub (fun j => (j : ℝ) ^ (1 - α)), Nat.cast_zero,
        Real.zero_rpow (sub_pos.mpr hα1).ne', sub_zero]

private lemma cos_arc_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (N r M : ℕ) (hN : 0 < N) (hr : 2 * r ≤ N) (hM : M ≤ N) :
    |∑ i ∈ range M, ((i + 1 : ℕ) : ℝ) ^ (-α) *
        Real.cos (2 * π * r / N * ((i + 1 : ℕ) : ℝ))| ≤
      (1 / (1 - α) + 1) * ((N : ℝ) / (1 + r)) ^ (1 - α) := by
  let t := (N : ℝ) / (1 + r)
  let L := ⌊t⌋₊
  let θ := 2 * π * r / N
  let f (i : ℕ) := ((i : ℝ) + 1) ^ (-α) * Real.cos (θ * i + θ)
  have ht : 0 < t := by dsimp [t]; positivity
  have head : ∀ k ≤ L, |∑ i ∈ range k, f i| ≤ t ^ (1 - α) / (1 - α) := by
    intro k hk
    refine (cos_head_bound hα0 hα1 θ k).trans ?_
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) ((Nat.cast_le.mpr hk).trans (Nat.floor_le ht.le))
        (sub_nonneg.mpr hα1.le)) (sub_nonneg.mpr hα1.le)
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  change |∑ i ∈ range M, f i| ≤ (1 / (1 - α) + 1) * t ^ (1 - α)
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  rcases le_total M L with h | h
  · exact (head M h).trans (le_add_of_nonneg_right (by positivity))
  have split := sum_range_add f L (M - L)
  rw [Nat.add_sub_of_le h] at split
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add (head L le_rfl) ?_)
  let w (i : ℕ) := ((L : ℝ) + i + 1) ^ (-α)
  let u (i : ℕ) := Real.cos (θ * i + (θ * L + θ))
  have hf : (fun i => f (L + i)) = fun i => w i * u i := by
    funext i
    simp only [f, w, u, Nat.cast_add, mul_add]
    rw [add_comm (θ * L), add_assoc (θ * i)]
  have hw : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hα0.le)
  rw [hf]
  refine (weighted_block_bound w u hw (fun i => by dsimp [w]; positivity) (M - L) t
    (fun k hk => cos_block_bound N r k hN hr (by omega) (θ * L + θ))).trans ?_
  simp only [w, Nat.cast_zero, add_zero]
  calc
    _ ≤ t ^ (-α) * t := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht (Nat.lt_floor_add_one t).le (neg_nonpos.mpr hα0.le)) ht.le
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one, mul_comm]

theorem solution{α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (n : ℕ) (m : ZMod (n + 1)),
      |aN (n + 1) α m| ≤ C * (1 + (rho 0 m : ℝ)) ^ (α - 1) := by
  refine ⟨2 * (1 / (1 - α) + 1), fun n m => ?_⟩
  let r := rho 0 m
  have hr : 2 * r ≤ n + 1 := by
    dsimp [r]
    rw [rho_val]
    have := m.val_lt
    omega
  let f (k : ℕ) := (k : ℝ) ^ (-α) * Real.cos (2 * π * r / (n + 1 : ℕ) * k)
  have hf : f 0 = 0 := by simp [f, Real.zero_rpow (neg_ne_zero.mpr hα0.ne')]
  rw [aN_radial hα0, sum_rho n f hf, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ ((n + 1 : ℕ) : ℝ) ^ (α - 1))]
  have bound := cos_arc_bound hα0 hα1 (n + 1) r
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    (bound ((n + 1) / 2) (by omega) hr (by omega))
    (bound (n / 2) (by omega) hr (by omega)))) (by positivity)).trans_eq ?_
  dsimp [r]
  rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by positivity),
    Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
  field_simp
  ring
