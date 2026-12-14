-- Prove2me | solution 1 for Tarlowski2026.theorem_1_1_digits_all
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:26:26.42067+00:00
-- url     : https://prove2.me/submissions/c04473da-3cb1-4c03-b89a-f240e4b4f5bd

import Theorems.hex_79.hex_c6.Thm_Tarlowski2026_family_exists
import Theorems.hex_fb.hex_2f.Thm_Tarlowski2026_theorem_1_1

/-!
Digit-level version of Dawid Tarłowski, arXiv:2612.12249v1, Theorem 1.1.
The recurrence (2.3) holds for finite counts on complete blocks. For each
fixed threshold we get exact frequencies at multiples of a suitable length.
-/

open Filter Topology Tarlowski2026

namespace DigitTail

private lemma units_digit {b d : ℕ} (hb : 2 ≤ b) (hd : d < b) (n : ℕ) :
    digitSum b (b * n + d) = d + digitSum b n := by
  by_cases h : d ≠ 0 ∨ n ≠ 0
  · unfold digitSum
    rw [add_comm, Nat.digits_add b hb d n hd h, List.sum_cons]
  · push Not at h
    simp [h.1, h.2, digitSum]

private lemma no_carry {b d r : ℕ} (hb : 2 ≤ b) (h : d + r < b) (n t : ℕ) :
    delta b (t * b + r) (b * n + d) = delta b t n + r := by
  unfold delta
  rw [show b * n + d + (t * b + r) = b * (n + t) + (d + r) by ring,
      units_digit hb h, units_digit hb (show d < b by omega)]
  omega

private lemma carry {b d r : ℕ} (hb : 2 ≤ b) (hd : d < b) (hr : r < b)
    (h : b ≤ d + r) (n t : ℕ) :
    delta b (t * b + r) (b * n + d) = delta b (t + 1) n + r - b := by
  unfold delta
  have he : b * n + d + (t * b + r) = b * (n + (t + 1)) + (d + r - b) := by
    rw [mul_add, mul_add, mul_one, mul_comm b t]
    omega
  rw [he, units_digit hb (show d + r - b < b by omega), units_digit hb hd]
  omega

private lemma one_le_bound {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : delta b 1 n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hd := Nat.mod_lt n (show 0 < b by omega)
    rw [← Nat.div_add_mod n b, show 1 = 0 * b + 1 by simp]
    by_cases h : n % b + 1 < b
    · rw [no_carry hb h]
      simp [delta]
    · rw [carry hb hd (show 1 < b by omega) (by omega)]
      have hn : 0 < n := by by_contra! h'; simp [show n = 0 by omega] at h; omega
      have := ih (n / b) (Nat.div_lt_self hn hb)
      simp only [zero_add]
      omega

private lemma constant_count (p : ℕ → Prop) [DecidablePred p] (m : ℕ)
    (Q : Prop) [Decidable Q] (h : ∀ i < m, p i ↔ Q) :
    Nat.count p m = if Q then m else 0 := by
  rw [Nat.count_eq_card_filter_range]
  split_ifs with hQ
  · rw [Finset.filter_true_of_mem (fun i hi => (h i (Finset.mem_range.mp hi)).mpr hQ),
        Finset.card_range]
  · rw [Finset.filter_false_of_mem (fun i hi => mt (h i (Finset.mem_range.mp hi)).mp hQ),
        Finset.card_empty]

private def hits (b t : ℕ) (x : ℤ) (N : ℕ) :=
  Nat.count (fun n => x ≤ delta b t n) N

/-- Count by quotient, splitting the last digit according to whether it carries. -/
private lemma block_count {b r : ℕ} (hb : 2 ≤ b) (hr : r < b) (t : ℕ) (x : ℤ) (N : ℕ) :
    hits b (t * b + r) x (b * N) =
    (b - r) * hits b t (x - r) N + r * hits b (t + 1) (x + b - r) N := by
  unfold hits
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.count_succ, Nat.count_succ]
    have split_last (p : ℕ → Prop) [DecidablePred p] :
        Nat.count p b = Nat.count p (b - r) + Nat.count (fun d => p (b - r + d)) r := by
      rw [← Nat.count_add, Nat.sub_add_cancel hr.le]
    rw [split_last (fun d => x ≤ delta b (t * b + r) (b * N + d))]
    rw [constant_count _ (b - r) (x - r ≤ delta b t N) (by
          intro d hd
          rw [no_carry hb (show d + r < b by omega)]
          omega)]
    rw [constant_count _ r (x + b - r ≤ delta b (t + 1) N) (by
          intro d hd
          rw [carry hb (show b - r + d < b by omega) hr (by omega)]
          omega)]
    split_ifs <;> ring

private def Exact (b t : ℕ) (x : ℤ) (a : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, (hits b t x (L * m) : ℝ) = (L : ℝ) * m * a

private lemma exact_zero {b : ℕ} {H : ℕ → ℤ → ℝ} (hH : IsTailFamily b H) (x : ℤ) :
    Exact b 0 x (H 0 x) := by
  refine ⟨1, by decide, fun m => ?_⟩
  unfold hits
  rw [constant_count _ _ (x ≤ 0) (by simp [delta]), hH.1]
  split_ifs <;> simp

private lemma exact_step {b r : ℕ} (hb : 2 ≤ b) (hr : r < b)
    {H : ℕ → ℤ → ℝ} (hH : IsTailFamily b H) (t : ℕ) (x : ℤ)
    (lo : Exact b t (x - r) (H t (x - r)))
    (hi : Exact b (t + 1) (x + b - r) (H (t + 1) (x + b - r))) :
    Exact b (t * b + r) x (H (t * b + r) x) := by
  obtain ⟨L, hL, h₁⟩ := lo
  obtain ⟨K, hK, h₂⟩ := hi
  refine ⟨b * (L * K), by positivity, fun m => ?_⟩
  have h₁' := h₁ (K * m)
  have h₂' := h₂ (L * m)
  rw [← mul_assoc] at h₁'
  rw [← mul_assoc, mul_comm K L] at h₂'
  rw [mul_assoc b, block_count hb hr, hH.2.2 t r hr]
  push_cast [Nat.cast_sub hr.le]
  rw [h₁', h₂']
  push_cast
  have hb' : (b : ℝ) ≠ 0 := by positivity
  field_simp

-- For a unit shift the carry branch has the same shift but a higher threshold.
private lemma exact_one {b : ℕ} (hb : 2 ≤ b) {H : ℕ → ℤ → ℝ}
    (hH : IsTailFamily b H) (x : ℤ) : Exact b 1 x (H 1 x) := by
  by_cases hx : 1 < x
  · have hz : H 1 x = 0 := by
      rw [hH.2.1, tail1]
      have h (j : ℕ) : ¬ x ≤ 1 - ((b : ℤ) - 1) * j := by
        have := mul_nonneg (show 0 ≤ (b : ℤ) - 1 by omega) (Int.natCast_nonneg j)
        omega
      simp [h]
    refine ⟨1, by decide, fun m => ?_⟩
    unfold hits
    rw [constant_count _ _ False (by
      intro i _
      have := one_le_bound hb i
      exact iff_of_false (by omega) id), hz]
    simp
  · have hi := exact_one hb hH (x + b - 1)
    simpa using exact_step hb (show 1 < b by omega) hH 0 x (exact_zero hH _) hi
termination_by (2 - x).toNat
decreasing_by omega

private lemma exact_tail {b : ℕ} (hb : 3 ≤ b) {H : ℕ → ℤ → ℝ}
    (hH : IsTailFamily b H) (t : ℕ) (x : ℤ) : Exact b t x (H t x) := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    match t with
    | 0 => exact exact_zero hH x
    | 1 => exact exact_one (by omega) hH x
    | t + 2 =>
      have hr := Nat.mod_lt (t + 2) (show 0 < b by omega)
      have hd := Nat.mod_add_div' (t + 2) b
      have hq : (t + 2) / b + 1 < t + 2 := by
        have := Nat.mul_le_mul_left ((t + 2) / b) hb
        omega
      have h := exact_step (by omega) hr hH ((t + 2) / b) x
        (ih _ (by omega) _) (ih _ hq _)
      rwa [add_comm (_ * b), hd] at h

/-- At most one incomplete block remains. Its discrepancy is at most the length. -/
private lemma to_density {b t : ℕ} {x : ℤ} {a : ℝ} (h : Exact b t x a) :
    HasDensity {n | x ≤ delta b t n} a := by
  obtain ⟨L, hL, hcount⟩ := h
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    have hu := hcount 1
    simp only [Nat.cast_one, mul_one] at hu
    have hpos : (0 : ℝ) < L := by positivity
    have hle : (hits b t x L : ℝ) ≤ L := by exact_mod_cast Nat.count_le _
    have hlo : (0 : ℝ) ≤ hits b t x L := by positivity
    constructor <;> nlinarith
  have hlim : Tendsto (fun N : ℕ => (hits b t x N : ℝ) / N) atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds (x := (L : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hnr : (0 : ℝ) < N := by positivity
    have hdis : |(hits b t x N : ℝ) - N * a| ≤ L := by
      have hr : (↑(N % L) : ℝ) < L := by exact_mod_cast Nat.mod_lt N hL
      have hlow : (0 : ℝ) ≤ ↑(N % L) * a := mul_nonneg (by positivity) ha.1
      have hupp : (↑(N % L) : ℝ) * a ≤ L :=
        (mul_le_of_le_one_right (by positivity) ha.2).trans hr.le
      let p := fun i => x ≤ delta b t (L * (N / L) + i)
      have ht : (Nat.count p (N % L) : ℝ) ≤ ↑(N % L) := by exact_mod_cast Nat.count_le p
      have he : hits b t x N = hits b t x (L * (N / L)) + Nat.count p (N % L) := by
        unfold hits
        dsimp [p]
        rw [← Nat.count_add, Nat.div_add_mod]
      rw [he, Nat.cast_add, hcount]
      have decomp : (N : ℝ) = L * (↑(N / L) : ℝ) + ↑(N % L) := by
        exact_mod_cast (Nat.div_add_mod N L).symm
      rw [decomp, add_mul, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nat.count p (N % L))]
    rw [Real.norm_eq_abs, div_sub' hnr.ne', abs_div, abs_of_pos hnr]
    exact div_le_div_of_nonneg_right hdis hnr.le
  unfold HasDensity
  convert hlim using 1
  funext N
  simp only [hits, Nat.count_eq_card_filter_range, Set.mem_ofPred_eq]

theorem density {b : ℕ} (hb : 3 ≤ b) {H : ℕ → ℤ → ℝ}
    (hH : IsTailFamily b H) (t : ℕ) (x : ℤ) :
    HasDensity {n | x ≤ delta b t n} (H t x) :=
  to_density (exact_tail hb hH t x)

end DigitTail

theorem solution (b : ℕ) (hb : 3 ≤ b) :
    {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, α < 1 / 2 ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite ∧
      {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, 1 / 2 < α ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite := by
  obtain ⟨H, hH⟩ := family_exists b (by omega)
  obtain ⟨lo, hi⟩ := theorem_1_1 b hb H hH
  exact ⟨lo.mono (fun t ht => ⟨ht.1, H t 0, ht.2, DigitTail.density hb hH t 0⟩),
         hi.mono (fun t ht => ⟨ht.1, H t 0, ht.2, DigitTail.density hb hH t 0⟩)⟩
