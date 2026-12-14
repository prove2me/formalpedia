-- Prove2me | solution 1 for TernaryGoldbach.MinorArcs.S2_le_53_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T01:30:18.821009+00:00
-- url     : https://prove2.me/submissions/f0335661-d3d0-48cb-81d9-b8adc4187cb6

import Mathlib
import Definitions.hex_b0.hex_5b.Def_TG27
import Definitions.hex_cb.hex_f2.Def_TG21
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Theorems.hex_86.hex_7a.Thm_Helfgott_large_sieve_opt_core
open MeasureTheory
open scoped BigOperators Classical
open Real Finset

namespace CleanS253

open TernaryGoldbach (e)
open TernaryGoldbach.MinorArcs

/-- Large sieve (optimal), imported from the Mathlib-only wrapper (no definition-line clash). -/
theorem large_sieve_opt_clean {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [TernaryGoldbach.e] using Helfgott.large_sieve_opt_core s α hδ hδ1 hsep M N a

/-- The large sieve (optimal form) for `S(β)`. -/
theorem large_sieve_primes_clean {ι : Type*} (s : Finset ι) (β : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(β r - β r') - round (β r - β r')|)
    {W' W : ℝ} (_hW' : 0 ≤ W') :
    ∑ r ∈ s, ‖primeExpSum W' W (β r)‖ ^ 2 ≤ (W - W' + δ⁻¹) * logSqSum W' W := by
  rcases lt_or_ge ⌊W'⌋₊ ⌊W⌋₊ with hlt | hge
  · set M := ⌊W'⌋₊
    set N := ⌊W⌋₊ - M
    have hMN : M + N = ⌊W⌋₊ := by omega
    set a : ℕ → ℂ := fun n => if n.Prime then (Real.log n : ℂ) else 0
    have hS : ∀ t, primeExpSum W' W t = ∑ n ∈ Ioc M (M + N), a n * e (t * n) := by
      intro t
      rw [primeExpSum, hMN, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      simp only [a]; split_ifs <;> simp
    have hL : logSqSum W' W = ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
      rw [logSqSum, hMN, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      simp only [a]; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
    simp_rw [hS]
    rw [hL]
    refine (large_sieve_opt_clean s β hδ hδ1 hsep M N a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    have hW0 : 0 ≤ W := by
      by_contra h; push Not at h
      have : ⌊W⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
      omega
    have h1 : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hW0
    have h2 : W' < (⌊W'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one W'
    have hN : (N : ℝ) = ⌊W⌋₊ - ⌊W'⌋₊ := by
      simp only [N, M]; rw [Nat.cast_sub hlt.le]
    rw [hN]; linarith
  · have hempty : Ioc ⌊W'⌋₊ ⌊W⌋₊ = ∅ := Ioc_eq_empty (not_lt.2 hge)
    simp [primeExpSum, logSqSum, hempty]

set_option maxHeartbeats 1000000 in
/-- **[H, Lemma 5.2.3], (5.50)**, clean version. -/
theorem lemma_5_2_3_a_clean {α Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hqQ : (q : ℝ) ≤ Q) {W' W : ℝ} (hW' : 0 ≤ W')
    (hWW : W' ≤ W) (A₀ A₁ : ℝ) :
    oddSqSum α W' W A₀ A₁ ≤
      ⌈(A₁ - A₀) / min (2 * (q : ℝ)) Q⌉₊ * ((W - W' + 2 * q) * logSqSum W' W) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 0 < Q := hq0.trans_le hqQ
  set K := min q ⌈Q / 2⌉₊ with hKdef
  have hK1 : 1 ≤ K := le_min hq (Nat.one_le_iff_ne_zero.2 (by
    rw [ne_eq, Nat.ceil_eq_zero, not_le]; positivity))
  have hKq : K ≤ q := min_le_left _ _
  have hKQ : (K : ℝ) - 1 < Q / 2 := by
    have : (K : ℝ) ≤ ⌈Q / 2⌉₊ := by exact_mod_cast min_le_right _ _
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q / 2 by positivity)
    linarith
  have h2K : 1 ≤ 2 * K := by omega
  set J := ⌈(A₁ - A₀) / ((2 * K : ℕ) : ℝ)⌉₊
  have hP := logSqSum_nonneg W' W
  have hB0 : 0 ≤ (W - W' + 2 * q) * logSqSum W' W := mul_nonneg (by linarith) hP
  have hblocks := sum_Ioc_le_blocks (G := fun m : ℤ => if Odd m then ‖primeExpSum W' W (α * m)‖ ^ 2 else 0)
    (fun m => by split_ifs; exacts [sq_nonneg _, le_rfl]) h2K J A₀ A₁ (nblocks_spec (by positivity))
  rw [oddSqSum]
  refine hblocks.trans ?_
  -- Each block.
  have hblock : ∀ j ∈ range J,
      ∑ m ∈ Ioc ⌊A₀ + j * ((2 * K : ℕ) : ℝ)⌋ ⌊min (A₀ + (j + 1) * ((2 * K : ℕ) : ℝ)) A₁⌋,
        (if Odd m then ‖primeExpSum W' W (α * m)‖ ^ 2 else 0) ≤
        (W - W' + 2 * q) * logSqSum W' W := by
    intro j _
    set y := A₀ + j * ((2 * K : ℕ) : ℝ)
    set B := Ioc ⌊y⌋ ⌊min (A₀ + (j + 1) * ((2 * K : ℕ) : ℝ)) A₁⌋
    have hBsub : ∀ m ∈ B, ⌊y⌋ < m ∧ m ≤ ⌊y⌋ + 2 * K := by
      intro m hm
      rw [mem_Ioc] at hm
      refine ⟨hm.1, hm.2.trans ?_⟩
      have h1 : min (A₀ + (j + 1) * ((2 * K : ℕ) : ℝ)) A₁ ≤ y + ((2 * K : ℕ) : ℤ) := by
        have := min_le_left (A₀ + (j + 1) * ((2 * K : ℕ) : ℝ)) A₁
        simp only [y]; push_cast at this ⊢; linarith
      have := Int.floor_mono h1
      rw [Int.floor_add_intCast] at this
      push_cast at this ⊢; exact this
    rw [← sum_filter]
    have hls := large_sieve_primes_clean (B.filter Odd) (fun m : ℤ => α * m) (δ := 1 / (2 * q))
      (W' := W') (W := W)
      (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by
        intro m hm m' hm' hne
        rw [mem_filter] at hm hm'
        have h1 := hBsub m hm.1
        have h2 := hBsub m' hm'.1
        have hdiff : |((m - m' : ℤ) : ℝ)| / 2 ≤ (K : ℝ) - 1 := by
          obtain ⟨u, hu⟩ := hm.2
          obtain ⟨u', hu'⟩ := hm'.2
          have h3 : |m - m'| ≤ 2 * (K : ℤ) - 2 := by rw [abs_le]; constructor <;> omega
          have h4 : ((|m - m'| : ℤ) : ℝ) ≤ 2 * (K : ℝ) - 2 := by exact_mod_cast h3
          rw [← Int.cast_abs]; push_cast at h4 ⊢; linarith
        have hsep := sep_odd hq hcop hα hQ hm.2 hm'.2 hne hdiff (by
          have : (K : ℝ) ≤ q := by exact_mod_cast hKq
          linarith)
        refine le_trans ?_ hsep
        have : ((K : ℝ) - 1) / (q * Q) ≤ (Q / 2) / (q * Q) :=
          div_le_div_of_nonneg_right hKQ.le (by positivity)
        have e : (Q / 2) / (q * Q) = 1 / (2 * q) := by field_simp
        have e2 : 1 / (q : ℝ) - 1 / (2 * q) = 1 / (2 * q) := by field_simp; ring
        linarith) hW'
    rw [one_div, inv_inv] at hls
    exact hls
  refine (sum_le_sum hblock).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB0
  rcases le_or_gt (A₁ - A₀) 0 with h | h
  · have : J = 0 := Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg h (by positivity))
    rw [this]; simp
  · exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_left h.le (lt_min (by positivity) hQ) (by
      push_cast
      have : (K : ℝ) = min (q : ℝ) (⌈Q / 2⌉₊ : ℝ) := by simp [hKdef]
      rw [this, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact min_le_min le_rfl (by linarith [Nat.le_ceil (Q / 2)])))

/-- **[H, (5.53)]**, clean version. -/
theorem prop_5_2_4_a_clean {α x Q ρ U' W' W : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hqρ : (q : ℝ) ≤ ρ * Q) (hx : 0 < x) (hW : 0 < W) (hW'W : W / 2 ≤ W')
    (hW'W' : W' ≤ W) (hU' : x / (2 * W) ≤ U') :
    S2 α x U' W' W ≤ (max 1 (2 * ρ) * (x / (8 * q) + x / (2 * W)) + W / 2 + 2 * q) *
      logSqSum W' W := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ : 0 < Q := by nlinarith
  have hqQ : (q : ℝ) ≤ Q := hqρ.trans (by nlinarith)
  have hL := logSqSum_nonneg W' W
  have h := lemma_5_2_3_a_clean hq hcop hα hqQ (by linarith) hW'W' (W' := W') (W := W) U' (x / W)
  rw [S2]
  refine h.trans ?_
  set m := min (2 * (q : ℝ)) Q
  have hm0 : 0 < m := lt_min (by positivity) hQ
  have hm : 1 / m ≤ max 1 (2 * ρ) / (2 * q) := by
    rcases min_choice (2 * (q : ℝ)) Q with h | h
    · rw [show m = 2 * (q : ℝ) from h, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [le_max_left 1 (2 * ρ)]
    · rw [show m = Q from h, div_le_div_iff₀ hQ (by positivity)]
      nlinarith [le_max_right 1 (2 * ρ)]
  set D := x / W - U'
  have hD : D ≤ x / (2 * W) := by
    simp only [D]; have : x / W - x / (2 * W) = x / (2 * W) := by field_simp; ring
    linarith
  have hM : 1 ≤ max 1 (2 * ρ) := le_max_left _ _
  have hB0 : 0 ≤ (W - W' + 2 * q) * logSqSum W' W := mul_nonneg (by linarith) hL
  rcases le_or_gt D 0 with hD0 | hD0
  · rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hD0 hm0.le)]
    simp only [Nat.cast_zero, zero_mul]
    have : 0 ≤ max 1 (2 * ρ) * (x / (8 * q) + x / (2 * W)) + W / 2 + 2 * q := by positivity
    positivity
  have hceil : (⌈D / m⌉₊ : ℝ) ≤ D / m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hL
  have hDm : D / m ≤ x / (2 * W) * (max 1 (2 * ρ) / (2 * q)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul hD hm (by positivity) (by positivity)
  calc (⌈D / m⌉₊ : ℝ) * (W - W' + 2 * q) ≤ (D / m + 1) * (W - W' + 2 * q) :=
        mul_le_mul_of_nonneg_right hceil (by linarith)
    _ = D / m * (W - W') + D / m * (2 * q) + (W - W' + 2 * q) := by ring
    _ ≤ x / (2 * W) * (max 1 (2 * ρ) / (2 * q)) * (W / 2) +
        x / (2 * W) * (max 1 (2 * ρ) / (2 * q)) * (2 * q) + (W / 2 + 2 * q) := by
        gcongr <;> linarith
    _ = _ := by field_simp; ring

end CleanS253

theorem solution {α x Q ρ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hqρ : (q : ℝ) ≤ ρ * Q)
    (hx : 0 < x) {U V : ℕ} {W : ℝ} (hV : 0 < (V : ℝ)) (hVW : (V : ℝ) ≤ W) :
    TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * (max 1 (2 * ρ) * x ^ 2 / (16 * q) + q * x) / x + max 1 (2 * ρ) * x / (2 * W) + W / 2) *
        TernaryGoldbach.MinorArcs.logSqSum (max V (W / 2)) W := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hW : 0 < W := by linarith
  have h := CleanS253.prop_5_2_4_a_clean hq hcop hα hρ hρ1 hqρ hx hW (le_max_right _ _)
    (max_le hVW (by linarith))
    (le_max_right _ _) (U' := max (U : ℝ) (x / (2 * W)))
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp; ring
