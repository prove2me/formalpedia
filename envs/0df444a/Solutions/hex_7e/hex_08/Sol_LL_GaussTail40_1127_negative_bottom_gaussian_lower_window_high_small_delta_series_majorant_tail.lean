-- Prove2me | solution 1 for LL_GaussTail40_1127.negative_bottom_gaussian_lower_window_high_small_delta_series_majorant_tail
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:59:24.129086+00:00
-- url     : https://prove2.me/submissions/3c4ec718-092e-411e-bc17-36f2bc47b146

import Mathlib

open Real

namespace Sol_LL_GaussTail1127

noncomputable section

/-- If `f ≥ 0` and `f (n+2) ≤ ρ f n` beyond `N`, then `f` is summable with an explicit tail. -/
lemma geom2_tail (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (N : ℕ)
    (hrec : ∀ n, N ≤ n → f (n + 2) ≤ ρ * f n) :
    Summable f ∧ ∑' n, f (n + N) ≤ (f N + f (N + 1)) / (1 - ρ) := by
  set g : ℕ → ℝ := fun n => f (n + N) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => hf _
  have hgrec : ∀ n, g (n + 2) ≤ ρ * g n := fun n => by
    simp only [hg]
    rw [show n + 2 + N = (n + N) + 2 by ring]
    exact hrec _ (by omega)
  have hev : ∀ k, g (2 * k) ≤ ρ ^ k * g 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
      calc g (2 * k + 2) ≤ ρ * g (2 * k) := hgrec _
        _ ≤ ρ * (ρ ^ k * g 0) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ k * ρ * g 0 := by ring
  have hod : ∀ k, g (2 * k + 1) ≤ ρ ^ k * g 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_succ]
      calc g ((2 * k + 1) + 2) ≤ ρ * g (2 * k + 1) := hgrec _
        _ ≤ ρ * (ρ ^ k * g 1) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ k * ρ * g 1 := by ring
  have hgeo := summable_geometric_of_lt_one hρ0 hρ
  have hse : Summable (fun k => g (2 * k)) :=
    (hgeo.mul_right (g 0)).of_nonneg_of_le (fun k => hg0 _) hev
  have hso : Summable (fun k => g (2 * k + 1)) :=
    (hgeo.mul_right (g 1)).of_nonneg_of_le (fun k => hg0 _) hod
  have hsg : Summable g := hse.even_add_odd hso
  refine ⟨(summable_nat_add_iff N).1 hsg, ?_⟩
  show ∑' n, g n ≤ _
  rw [← tsum_even_add_odd hse hso]
  have h1 : ∑' k, g (2 * k) ≤ ∑' k, ρ ^ k * g 0 := hse.tsum_le_tsum hev (hgeo.mul_right _)
  have h2 : ∑' k, g (2 * k + 1) ≤ ∑' k, ρ ^ k * g 1 := hso.tsum_le_tsum hod (hgeo.mul_right _)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ] at h1 h2
  have e0 : g 0 = f N := by simp [hg]
  have e1 : g 1 = f (N + 1) := by simp [hg, add_comm]
  rw [e0] at h1
  rw [e1] at h2
  have hpos : 0 < 1 - ρ := by linarith
  calc ∑' k, g (2 * k) + ∑' k, g (2 * k + 1) ≤ (1 - ρ)⁻¹ * f N + (1 - ρ)⁻¹ * f (N + 1) :=
        add_le_add h1 h2
    _ = (f N + f (N + 1)) / (1 - ρ) := by field_simp

lemma Gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = Real.Gamma x * ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : x + (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih]
    ring

lemma Gamma_quarter_le : Real.Gamma (1 / 4) ≤ 4 := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := 2) (a := 3 / 4)
    (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.Gamma_one, Real.Gamma_two, Real.one_rpow, Real.one_rpow, mul_one] at h
  have e : (3 / 4 : ℝ) + 1 / 4 * 2 = 1 / 4 + 1 := by norm_num
  rw [e, Real.Gamma_add_one (by norm_num)] at h
  linarith

lemma Gamma_three_quarter_le : Real.Gamma (3 / 4) ≤ 4 / 3 := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := 2) (a := 1 / 4)
    (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.Gamma_one, Real.Gamma_two, Real.one_rpow, Real.one_rpow, mul_one] at h
  have e : (1 / 4 : ℝ) + 3 / 4 * 2 = 3 / 4 + 1 := by norm_num
  rw [e, Real.Gamma_add_one (by norm_num)] at h
  linarith

lemma rpow_quarter_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ c := by
  calc x ^ (1 / 4 : ℝ) ≤ (c ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = c := by
        rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hc (by norm_num)

lemma two_rpow_quarter : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 119 / 100 :=
  rpow_quarter_le (by norm_num) (by norm_num) (by norm_num)

lemma two_rpow_three_quarter : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 1682 / 1000 := by
  rw [show (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 4) by norm_num, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  exact rpow_quarter_le (by norm_num) (by norm_num) (by norm_num)

lemma pi_sq_le : π ^ 2 ≤ 987 / 100 := by
  have := Real.pi_lt_d4
  have := Real.pi_pos
  nlinarith

/-! ### The `s2g8` majorant (GaussTail70). -/

def a (n : ℕ) : ℝ :=
  (3 * π / 2) ^ n / (n.factorial : ℝ) *
    ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  unfold a
  have := Real.pi_pos
  positivity

lemma a_rec (n : ℕ) : a (n + 2) =
    a n * ((3 * π / 2) ^ 2 * 2 * ((n : ℝ) / 2 + 1 / 4) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  unfold a
  have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2 - 3 / 4) = (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * 2 := by
    rw [show ((n + 2 : ℕ) : ℝ) / 2 - 3 / 4 = ((n : ℝ) / 2 - 3 / 4) + 1 by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have hgam : Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1 / 4) =
      ((n : ℝ) / 2 + 1 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4) := by
    rw [show ((n + 2 : ℕ) : ℝ) / 2 + 1 / 4 = ((n : ℝ) / 2 + 1 / 4) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hfac, hpow, hgam, pow_add]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma a_step (n : ℕ) (hn : 70 ≤ n) : a (n + 2) ≤ 31 / 100 * a n := by
  rw [a_rec, mul_comm (31 / 100 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (a_nonneg n)
  have hn' : (70 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_sq_le]

lemma a70_le : a 70 ≤ (3 * (31416 / 10000) / 2) ^ 70 / ((70 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (34 : ℕ) * (119 / 100) * (4 * ∏ j ∈ Finset.range 35, (1 / 4 + (j : ℝ)))) := by
  unfold a
  have e1 : ((70 : ℕ) : ℝ) / 2 - 3 / 4 = ((34 : ℕ) : ℝ) + 1 / 4 := by norm_num
  have e2 : ((70 : ℕ) : ℝ) / 2 + 1 / 4 = 1 / 4 + ((35 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_natCast, Gamma_add_nat (by norm_num)]
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  gcongr
  · linarith
  · exact two_rpow_quarter
  · exact Gamma_quarter_le

lemma a71_le : a 71 ≤ (3 * (31416 / 10000) / 2) ^ 71 / ((71 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (34 : ℕ) * (1682 / 1000) * (4 / 3 * ∏ j ∈ Finset.range 35, (3 / 4 + (j : ℝ)))) := by
  unfold a
  have e1 : ((71 : ℕ) : ℝ) / 2 - 3 / 4 = ((34 : ℕ) : ℝ) + 3 / 4 := by norm_num
  have e2 : ((71 : ℕ) : ℝ) / 2 + 1 / 4 = 3 / 4 + ((35 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_natCast, Gamma_add_nat (by norm_num)]
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  gcongr
  · linarith
  · exact two_rpow_three_quarter
  · exact Gamma_three_quarter_le

lemma cert70 : ((3 * (31416 / 10000) / 2) ^ 70 / ((70 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (34 : ℕ) * (119 / 100) * (4 * ∏ j ∈ Finset.range 35, (1 / 4 + (j : ℝ)))) +
    (3 * (31416 / 10000) / 2) ^ 71 / ((71 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (34 : ℕ) * (1682 / 1000) * (4 / 3 * ∏ j ∈ Finset.range 35, (3 / 4 + (j : ℝ))))) /
    (1 - 31 / 100) ≤ 1 / 1000 := by
  have hq : ((3 * (31416 / 10000) / 2 : ℚ) ^ 70 / ((70 : ℕ).factorial : ℚ) *
    ((2 : ℚ) ^ (34 : ℕ) * (119 / 100) * (4 * ∏ j ∈ Finset.range 35, (1 / 4 + (j : ℚ)))) +
    (3 * (31416 / 10000) / 2 : ℚ) ^ 71 / ((71 : ℕ).factorial : ℚ) *
    ((2 : ℚ) ^ (34 : ℕ) * (1682 / 1000) * (4 / 3 * ∏ j ∈ Finset.range 35, (3 / 4 + (j : ℚ))))) /
    (1 - 31 / 100) ≤ 1 / 1000 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

theorem s2g8_maj_summable :
    Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) :=
  (geom2_tail a a_nonneg (by norm_num) (by norm_num) 70 a_step).1

theorem s2g8_maj_tail :
    ∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
        ((2 : ℝ) ^ (((n + 70 : ℕ) : ℝ) / 2 - 3 / 4) * Real.Gamma (((n + 70 : ℕ) : ℝ) / 2 + 1 / 4)) ≤
      1 / 1000 := by
  have h := (geom2_tail a a_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 100) (by norm_num) 70 a_step).2
  have h71 : a (70 + 1) = a 71 := rfl
  rw [h71] at h
  calc ∑' n : ℕ, a (n + 70) ≤ (a 70 + a 71) / (1 - 31 / 100) := h
    _ ≤ _ := by gcongr; exact a70_le; exact a71_le
    _ ≤ 1 / 1000 := cert70

/-! ### The small-twist majorant (GaussTail40). -/

def b (n : ℕ) : ℝ :=
  π ^ n / (n.factorial : ℝ) *
    ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) * Real.Gamma (((1 / 2 : ℝ) + n) / 2))

lemma b_nonneg (n : ℕ) : 0 ≤ b n := by
  unfold b
  have := Real.pi_pos
  positivity

lemma b_rec (n : ℕ) : b (n + 2) =
    b n * (π ^ 2 * 2 * (((1 / 2 : ℝ) + n) / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  unfold b
  have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 2 : ℕ) : ℝ)) / 2 - 1) =
      (2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) * 2 := by
    rw [show ((1 / 2 : ℝ) + ((n + 2 : ℕ) : ℝ)) / 2 - 1 = (((1 / 2 : ℝ) + n) / 2 - 1) + 1 by
      push_cast; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have hgam : Real.Gamma (((1 / 2 : ℝ) + ((n + 2 : ℕ) : ℝ)) / 2) =
      (((1 / 2 : ℝ) + n) / 2) * Real.Gamma (((1 / 2 : ℝ) + n) / 2) := by
    rw [show ((1 / 2 : ℝ) + ((n + 2 : ℕ) : ℝ)) / 2 = (((1 / 2 : ℝ) + n) / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hfac, hpow, hgam, pow_add]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma b_step (n : ℕ) (hn : 40 ≤ n) : b (n + 2) ≤ 1 / 4 * b n := by
  rw [b_rec, mul_comm (1 / 4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (b_nonneg n)
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_sq_le]

lemma b40_le : b 40 ≤ (31416 / 10000) ^ 40 / ((40 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (19 : ℕ) * (119 / 100) * (4 * ∏ j ∈ Finset.range 20, (1 / 4 + (j : ℝ)))) := by
  unfold b
  have e1 : ((1 / 2 : ℝ) + ((40 : ℕ) : ℝ)) / 2 - 1 = ((19 : ℕ) : ℝ) + 1 / 4 := by norm_num
  have e2 : ((1 / 2 : ℝ) + ((40 : ℕ) : ℝ)) / 2 = 1 / 4 + ((20 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_natCast, Gamma_add_nat (by norm_num)]
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  gcongr
  · linarith
  · exact two_rpow_quarter
  · exact Gamma_quarter_le

lemma b41_le : b 41 ≤ (31416 / 10000) ^ 41 / ((41 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (19 : ℕ) * (1682 / 1000) * (4 / 3 * ∏ j ∈ Finset.range 20, (3 / 4 + (j : ℝ)))) := by
  unfold b
  have e1 : ((1 / 2 : ℝ) + ((41 : ℕ) : ℝ)) / 2 - 1 = ((19 : ℕ) : ℝ) + 3 / 4 := by norm_num
  have e2 : ((1 / 2 : ℝ) + ((41 : ℕ) : ℝ)) / 2 = 3 / 4 + ((20 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_natCast, Gamma_add_nat (by norm_num)]
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  gcongr
  · linarith
  · exact two_rpow_three_quarter
  · exact Gamma_three_quarter_le

lemma cert40 : ((31416 / 10000) ^ 40 / ((40 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (19 : ℕ) * (119 / 100) * (4 * ∏ j ∈ Finset.range 20, (1 / 4 + (j : ℝ)))) +
    (31416 / 10000) ^ 41 / ((41 : ℕ).factorial : ℝ) *
    ((2 : ℝ) ^ (19 : ℕ) * (1682 / 1000) * (4 / 3 * ∏ j ∈ Finset.range 20, (3 / 4 + (j : ℝ))))) /
    (1 - 1 / 4) ≤ 1 / 10000 := by
  have hq : (((31416 / 10000 : ℚ)) ^ 40 / ((40 : ℕ).factorial : ℚ) *
    ((2 : ℚ) ^ (19 : ℕ) * (119 / 100) * (4 * ∏ j ∈ Finset.range 20, (1 / 4 + (j : ℚ)))) +
    (31416 / 10000 : ℚ) ^ 41 / ((41 : ℕ).factorial : ℚ) *
    ((2 : ℚ) ^ (19 : ℕ) * (1682 / 1000) * (4 / 3 * ∏ j ∈ Finset.range 20, (3 / 4 + (j : ℚ))))) /
    (1 - 1 / 4) ≤ 1 / 10000 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

theorem gt40_main :
    Summable (fun n : ℕ => π ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2)) ≤ 1 / 10000 := by
  have h := geom2_tail b b_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) 40 b_step
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have h41 : b (40 + 1) = b 41 := rfl
  rw [h41] at h2
  calc ∑' n : ℕ, b (n + 40) ≤ (b 40 + b 41) / (1 - 1 / 4) := h2
    _ ≤ _ := by gcongr; exact b40_le; exact b41_le
    _ ≤ 1 / 10000 := cert40

end

end Sol_LL_GaussTail1127

theorem solution :
    Summable (fun n : ℕ => π ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2)) ≤ 1 / 10000 := Sol_LL_GaussTail1127.gt40_main
