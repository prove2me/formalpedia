-- Prove2me | solution 1 for ExactKMeans.ProductReduction.plane_defect_bound
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T23:29:30.657898+00:00
-- url     : https://prove2.me/submissions/10b3cdd6-724d-4ce5-a352-8226bf32f0b3

import Mathlib

open scoped BigOperators
open Finset

namespace KMeansL15

/-- Indicator of an odd entry `1` in a `{0,1,2}`-valued sequence. -/
def ind (x : ℤ) : ℤ := if x = 1 then 1 else 0

lemma ind_nonneg (x : ℤ) : 0 ≤ ind x := by unfold ind; split_ifs <;> norm_num

/-- For a `{0,1,2}`-valued sequence `g`, weights `2i+1` dominate `A² + W²`. -/
lemma weighted_sq (g : ℕ → ℤ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 2) : ∀ n : ℕ,
    (∑ i ∈ range n, g i) ^ 2 + (∑ i ∈ range n, ind (g i)) ^ 2 ≤
        2 * ∑ i ∈ range n, g i * (2 * i + 1) ∧
      ∑ i ∈ range n, (g i + ind (g i)) ≤ 2 * n ∧ 0 ≤ ∑ i ∈ range n, ind (g i)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := weighted_sq g hg n
    simp only [sum_range_succ]
    set A := ∑ i ∈ range n, g i
    set W := ∑ i ∈ range n, ind (g i)
    set Q := ∑ i ∈ range n, g i * (2 * (i : ℤ) + 1)
    have hAW : A + W ≤ 2 * n := by
      have : ∑ i ∈ range n, (g i + ind (g i)) = A + W := sum_add_distrib
      linarith
    have hcase : g n = 0 ∨ g n = 1 ∨ g n = 2 := by have := hg n; omega
    rw [sum_add_distrib] at h2 ⊢
    have hA : ∑ i ∈ range n, g i = A := rfl
    have hW : ∑ i ∈ range n, ind (g i) = W := rfl
    have hQ : ∑ i ∈ range n, g i * (2 * (i : ℤ) + 1) = Q := rfl
    rw [hA, hW] at h2 ⊢
    push_cast

    rcases hcase with h | h | h
    · have hi : ind (g n) = 0 := by simp [ind, h]
      rw [hi, h]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · have hi : ind (g n) = 1 := by simp [ind, h]
      rw [hi, h]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · have hi : ind (g n) = 0 := by simp [ind, h]
      rw [hi, h]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma ind_le (x : ℤ) (h0 : 0 ≤ x) : ind x ≤ x := by unfold ind; split_ifs <;> omega

lemma ind_eq_zero_of_sum {n : ℕ} (g : ℕ → ℤ) (h : ∑ i ∈ range n, ind (g i) = 0) :
    ∀ i < n, ind (g i) = 0 := by
  intro i hi
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => ind_nonneg (g j))).mp h i (mem_range.mpr hi)

/-- Bool to `{0,1}`. -/
def bz (x : Bool) : ℤ := if x then 1 else 0

lemma bz_cases (x : Bool) : (bz x = 0 ∧ x = false) ∨ (bz x = 1 ∧ x = true) := by
  cases x <;> simp [bz]

/-- Per-plane data relative to a threshold `s`. -/
def eps (P R : ℕ → Bool) (s l : ℕ) : ℤ := bz (P l) - bz (R l) - (if l < s then 1 else -1)
def wt (s l : ℕ) : ℤ := if l < s then 2 * (s : ℤ) - 2 * l - 1 else 2 * (l : ℤ) - 2 * s + 1
def kk (P R : ℕ → Bool) (l : ℕ) : ℤ := bz (P l) + bz (R l) - 1
def defect (P R : ℕ → Bool) (s L : ℕ) : ℤ :=
  2 * ∑ l ∈ range L, |eps P R s l| * wt s l - (∑ l ∈ range L, eps P R s l) ^ 2

lemma split_sum {L s : ℕ} (hs : s ≤ L) (f : ℕ → ℤ) :
    ∑ l ∈ range L, f l = ∑ i ∈ range s, f (s - 1 - i) + ∑ i ∈ range (L - s), f (s + i) := by
  conv_lhs => rw [← Nat.add_sub_cancel' hs]
  rw [sum_range_add, sum_range_reflect]

/-- The combinatorial core of one coordinate plane: `k² ≤ E`, and `E = 0` at `s = #P`
forces the prefix pattern. -/
theorem plane_defect (L s : ℕ) (hs : s ≤ L) (P R : ℕ → Bool) :
    (∑ l ∈ range L, kk P R l) ^ 2 ≤ defect P R s L ∧
      (((range L).filter (fun l => P l = true)).card = s → defect P R s L = 0 →
        ∀ l < L, (P l = true ↔ l < s) ∧ (R l = true ↔ s ≤ l)) := by
  set ga : ℕ → ℤ := fun i => eps P R s (s + i) with hga
  set gc : ℕ → ℤ := fun i => if i < s then -eps P R s (s - 1 - i) else 0 with hgc
  have nlt : ∀ i, ¬ (s + i < s) := fun i => by omega
  have hga_rng : ∀ i, 0 ≤ ga i ∧ ga i ≤ 2 := by
    intro i
    simp only [hga, eps, if_neg (nlt i)]
    rcases bz_cases (P (s + i)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases bz_cases (R (s + i)) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num
  have hgc_rng : ∀ i, 0 ≤ gc i ∧ gc i ≤ 2 := by
    intro i
    simp only [hgc]
    split_ifs with hi
    · simp only [eps, if_pos (by omega : s - 1 - i < s)]
      rcases bz_cases (P (s - 1 - i)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases bz_cases (R (s - 1 - i)) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num
    · norm_num
  have ta : ∀ i ∈ range (L - s), |eps P R s (s + i)| * wt s (s + i) = ga i * (2 * i + 1) := by
    intro i _
    have h := hga_rng i
    have : eps P R s (s + i) = ga i := rfl
    rw [this, abs_of_nonneg h.1]
    simp only [wt, if_neg (nlt i)]; push_cast; ring
  have tc : ∀ i ∈ range s, |eps P R s (s - 1 - i)| * wt s (s - 1 - i) = gc i * (2 * i + 1) := by
    intro i hi
    rw [mem_range] at hi
    have h := hgc_rng i
    have hgi : gc i = -eps P R s (s - 1 - i) := by simp only [hgc, if_pos hi]
    rw [hgi] at h ⊢
    rw [abs_of_nonpos (by linarith [h.1])]
    have hcast : ((s - 1 - i : ℕ) : ℤ) = (s : ℤ) - 1 - i := by omega
    simp only [wt, if_pos (by omega : s - 1 - i < s), hcast]; ring
  have teps : ∑ i ∈ range s, eps P R s (s - 1 - i) = -∑ i ∈ range s, gc i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [hgc, if_pos (mem_range.mp hi), neg_neg]
  set A := ∑ i ∈ range (L - s), ga i with hA
  set Cc := ∑ i ∈ range s, gc i with hCc
  set Qa := ∑ i ∈ range (L - s), ga i * (2 * (i : ℤ) + 1) with hQa
  set Qc := ∑ i ∈ range s, gc i * (2 * (i : ℤ) + 1) with hQc
  set Wa := ∑ i ∈ range (L - s), ind (ga i) with hWa
  set Wc := ∑ i ∈ range s, ind (gc i) with hWc
  have hE : defect P R s L = 2 * (Qc + Qa) - (A - Cc) ^ 2 := by
    unfold defect
    rw [split_sum hs (fun l => |eps P R s l| * wt s l), split_sum hs (fun l => eps P R s l)]
    rw [sum_congr rfl tc, sum_congr rfl ta, teps]
    ring
  obtain ⟨ha1, -, ha3⟩ := weighted_sq ga hga_rng (L - s)
  obtain ⟨hc1, -, hc3⟩ := weighted_sq gc hgc_rng s
  have hWaA : Wa ≤ A := sum_le_sum fun i _ => ind_le _ (hga_rng i).1
  have hWcC : Wc ≤ Cc := sum_le_sum fun i _ => ind_le _ (hgc_rng i).1
  -- the count `k`
  have tka : ∀ i ∈ range (L - s), |kk P R (s + i)| = ind (ga i) := by
    intro i _
    simp only [hga, eps, kk, ind, if_neg (nlt i)]
    rcases bz_cases (P (s + i)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases bz_cases (R (s + i)) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num
  have tkc : ∀ i ∈ range s, |kk P R (s - 1 - i)| = ind (gc i) := by
    intro i hi
    rw [mem_range] at hi
    simp only [hgc, eps, kk, ind, if_pos hi, if_pos (by omega : s - 1 - i < s)]
    rcases bz_cases (P (s - 1 - i)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases bz_cases (R (s - 1 - i)) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num
  have hka : |∑ i ∈ range (L - s), kk P R (s + i)| ≤ Wa :=
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl tka))
  have hkc : |∑ i ∈ range s, kk P R (s - 1 - i)| ≤ Wc :=
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl tkc))
  have hk : |∑ l ∈ range L, kk P R l| ≤ Wa + Wc := by
    rw [split_sum hs (kk P R)]
    exact (abs_add_le _ _).trans (by linarith)
  have hAC : Wa * Wc ≤ A * Cc := mul_le_mul hWaA hWcC hc3 (ha3.trans hWaA)
  have hlow : Wa ^ 2 + Wc ^ 2 + 2 * (A * Cc) ≤ defect P R s L := by rw [hE]; nlinarith
  refine ⟨?_, ?_⟩
  · have h2 : (∑ l ∈ range L, kk P R l) ^ 2 ≤ (Wa + Wc) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    nlinarith
  · intro hcard hE0
    rw [hE0] at hlow
    have hA0 : 0 ≤ A := ha3.trans hWaA
    have hC0 : 0 ≤ Cc := hc3.trans hWcC
    have hWa0 : Wa = 0 := by nlinarith
    have hWc0 : Wc = 0 := by nlinarith
    have hAC0 : A * Cc = 0 := by nlinarith
    -- every position carries exactly one of `P`, `R`
    have hone : ∀ l < L, bz (P l) + bz (R l) = 1 := by
      intro l hl
      by_cases hls : s ≤ l
      · have h0 := ind_eq_zero_of_sum ga hWa0 (l - s) (by omega)
        have hl' : s + (l - s) = l := by omega
        simp only [hga, eps, ind, hl', if_neg (by omega : ¬ l < s)] at h0
        rcases bz_cases (P l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] at h0 ⊢ <;> (try norm_num at h0) <;> (try norm_num)
      · have h0 := ind_eq_zero_of_sum gc hWc0 (s - 1 - l) (by omega)
        have hl' : s - 1 - (s - 1 - l) = l := by omega
        simp only [hgc, eps, ind, hl', if_pos (by omega : s - 1 - l < s),
          if_pos (by omega : l < s)] at h0
        rcases bz_cases (P l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] at h0 ⊢ <;> (try norm_num at h0) <;> (try norm_num)
    have hRP : ∀ l < L, (R l = true ↔ ¬ P l = true) := by
      intro l hl
      have := hone l hl
      revert this
      cases P l <;> cases R l <;> simp [bz]
    set F := (range L).filter (fun l => P l = true) with hF
    have hPF : ∀ l < L, (P l = true ↔ l ∈ F) := by
      intro l hl; simp [hF, mem_filter, mem_range, hl]
    have hFeq : F = range s := by
      rcases mul_eq_zero.mp hAC0 with h | h
      · -- no `P` at or after `s`
        have hz : ∀ i ∈ range (L - s), ga i = 0 :=
          (sum_eq_zero_iff_of_nonneg (fun i _ => (hga_rng i).1)).mp h
        have hsub : F ⊆ range s := by
          intro l hlF
          rw [hF, mem_filter, mem_range] at hlF
          rw [mem_range]
          by_contra hls
          have h0 := hz (l - s) (mem_range.mpr (by omega))
          have hl' : s + (l - s) = l := by omega
          simp only [hga, eps, hl', if_neg hls] at h0
          rcases bz_cases (P l) with ⟨h1, h1'⟩ | ⟨h1, -⟩
          · rw [h1'] at hlF; exact absurd hlF.2 (by simp)
          · rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] at h0 <;> norm_num at h0
        exact eq_of_subset_of_card_le hsub (by rw [card_range, hcard])
      · -- every position before `s` carries `P`
        have hz : ∀ i ∈ range s, gc i = 0 :=
          (sum_eq_zero_iff_of_nonneg (fun i _ => (hgc_rng i).1)).mp h
        have hsub : range s ⊆ F := by
          intro l hl
          rw [mem_range] at hl
          rw [hF, mem_filter, mem_range]
          refine ⟨by omega, ?_⟩
          have h0 := hz (s - 1 - l) (mem_range.mpr (by omega))
          have hl' : s - 1 - (s - 1 - l) = l := by omega
          simp only [hgc, eps, hl', if_pos (by omega : s - 1 - l < s), if_pos hl] at h0
          rcases bz_cases (P l) with ⟨h1, -⟩ | ⟨h1, h1'⟩
          · rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] at h0 <;> norm_num at h0
          · exact h1'
        exact (eq_of_subset_of_card_le hsub (by rw [card_range, hcard])).symm
    intro l hl
    have h1 : P l = true ↔ l < s := by rw [hPF l hl, hFeq, mem_range]
    refine ⟨h1, ?_⟩
    rw [hRP l hl, h1]; omega
end KMeansL15

open KMeansL15 in
theorem solution (L s : ℕ) (hs : s ≤ L) (P R : ℕ → Bool) :
    let bz : Bool → ℤ := fun x => if x then 1 else 0
    let eps : ℕ → ℤ := fun l => bz (P l) - bz (R l) - (if l < s then 1 else -1)
    let wt : ℕ → ℤ := fun l =>
      if l < s then 2 * (s : ℤ) - 2 * l - 1 else 2 * (l : ℤ) - 2 * s + 1
    let E : ℤ := 2 * ∑ l ∈ range L, |eps l| * wt l - (∑ l ∈ range L, eps l) ^ 2
    (∑ l ∈ range L, (bz (P l) + bz (R l) - 1)) ^ 2 ≤ E ∧
      (((range L).filter (fun l => P l = true)).card = s → E = 0 →
        ∀ l < L, (P l = true ↔ l < s) ∧ (R l = true ↔ s ≤ l)) :=
  plane_defect L s hs P R
