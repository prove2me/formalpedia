-- Prove2me | solution 1 for LefebvreVariations.erdos68_integer_separation_le_30
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:54:13.084834+00:00
-- url     : https://prove2.me/submissions/4024cac3-514a-4546-8b08-218aea220353

import Mathlib


/-!
Informal proof. Let x = ∑_{n≥0} 1/((n+2)! - 1) and S = ∑_{n<39} 1/((n+2)! - 1) (exact rational,
factorials 2! .. 40!). For k ≥ 41, 1/(k! - 1) ≤ 2/k! ≤ 2/(41! 2^(k-41)), so the tail is at most
4/41!. Hence S ≤ x ≤ S + 4/41!. For each 3 ≤ M ≤ 30 a kernel check in ℚ shows that with
k = ⌊M! S⌋ we have k + δ ≤ M! S and M! S + M! 4/41! + δ ≤ k + 1, δ = 1/(M(M+1)).
Then every integer m is either ≤ k or ≥ k+1, and M! x - m ≥ δ or m - M! x ≥ δ respectively.
-/

namespace Erdos68Sep

def S : ℚ := ∑ n ∈ Finset.range 39, 1 / (((n + 2).factorial : ℚ) - 1)

def ok (M : ℕ) : Bool :=
  decide ((⌊(M.factorial : ℚ) * S⌋ : ℚ) + 1 / ((M : ℚ) * (M + 1)) ≤ (M.factorial : ℚ) * S ∧
    (M.factorial : ℚ) * S + (M.factorial : ℚ) * (4 / (41).factorial) + 1 / ((M : ℚ) * (M + 1))
      ≤ (⌊(M.factorial : ℚ) * S⌋ : ℚ) + 1)

lemma ok_all : ∀ M ∈ Finset.Icc 3 30, ok M = true := by decide +kernel

lemma fact_ge (i : ℕ) : (41).factorial * 2 ^ i ≤ (41 + i).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 41 + (i + 1) = (41 + i) + 1 by ring, Nat.factorial_succ (41 + i), pow_succ]
    nlinarith [Nat.zero_le (41 + i), Nat.zero_le ((41).factorial * 2 ^ i)]

lemma tail_term (i : ℕ) :
    (1 : ℝ) / (((i + 39 + 2).factorial : ℝ) - 1) ≤ 2 / ((41).factorial : ℝ) * (1 / 2) ^ i := by
  have h1 : (((41).factorial * 2 ^ i : ℕ) : ℝ) ≤ ((i + 39 + 2).factorial : ℕ) := by
    exact_mod_cast (by rw [show i + 39 + 2 = 41 + i by ring]; exact fact_ge i)
  push_cast at h1
  set F : ℝ := (((i + 39 + 2).factorial : ℕ) : ℝ) with hF
  have hf : (1 : ℝ) ≤ ((41).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 41
  have hp : (0 : ℝ) < ((41).factorial : ℝ) * 2 ^ i := by positivity
  have h2 : (2 : ℝ) ≤ F := by
    have : (2 : ℝ) ≤ ((41).factorial : ℝ) * 2 ^ i := by
      have b : (2 : ℝ) ≤ 2 ^ i * 2 := by
        have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
        linarith
      have a : (2 : ℝ) ≤ ((41).factorial : ℝ) := by
        have : (2 : ℕ) ≤ (41).factorial := by decide +kernel
        exact_mod_cast this
      nlinarith [one_le_pow₀ (a := (2:ℝ)) (n := i) (by norm_num)]
    linarith
  have h3 : 1 / (F - 1) ≤ 2 / F := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h4 : 2 / F ≤ 2 / (((41).factorial : ℝ) * 2 ^ i) :=
    div_le_div_of_nonneg_left (by norm_num) hp h1
  refine h3.trans (h4.trans (le_of_eq ?_))
  rw [one_div, inv_pow]
  field_simp

lemma tail_sum (c : ℝ) (f : ℕ → ℝ) (hf : ∀ i, f i ≤ 2 / c * (1 / 2) ^ i)
    (hs : Summable f) : ∑' i, f i ≤ 4 / c := by
  have hg : Summable (fun i : ℕ => 2 / c * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (Summable.tsum_le_tsum hf hs hg).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma x_bounds :
    (S : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (((n + 2).factorial : ℝ) - 1) ∧
    ∑' n : ℕ, (1 : ℝ) / (((n + 2).factorial : ℝ) - 1) ≤ (S : ℝ) + 4 / ((41).factorial : ℝ) := by
  have hpos : ∀ n : ℕ, 0 < (1 : ℝ) / (((n + 2).factorial : ℝ) - 1) := by
    intro n
    have : (2 : ℝ) ≤ ((n + 2).factorial : ℕ) := by
      have : 2 ≤ (n + 2).factorial := by
        calc 2 = (2).factorial := by decide
          _ ≤ _ := Nat.factorial_le (by omega)
      exact_mod_cast this
    apply div_pos one_pos; linarith
  have hg : Summable (fun i : ℕ => 2 / ((41).factorial : ℝ) * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (((n + 2).factorial : ℝ) - 1)) := by
    rw [← summable_nat_add_iff 39]
    refine Summable.of_nonneg_of_le (fun n => (hpos _).le) (fun n => tail_term n) ?_
    exact hg
  have hsh : Summable (fun i : ℕ => (1 : ℝ) / ((((i + 39) + 2).factorial : ℝ) - 1)) :=
    (summable_nat_add_iff 39).mpr hsum
  have hsplit := hsum.sum_add_tsum_nat_add 39
  have hS : (S : ℝ) = ∑ n ∈ Finset.range 39, (1 : ℝ) / (((n + 2).factorial : ℝ) - 1) := by
    unfold S; push_cast; rfl
  have hnn : 0 ≤ ∑' i : ℕ, (1 : ℝ) / ((((i + 39) + 2).factorial : ℝ) - 1) :=
    tsum_nonneg (fun i => (hpos _).le)
  have hle : ∑' i : ℕ, (1 : ℝ) / ((((i + 39) + 2).factorial : ℝ) - 1) ≤ 4 / ((41).factorial : ℝ) :=
    tail_sum _ _ (fun i => tail_term i) hsh
  rw [hS]; constructor <;> linarith

lemma sep (M : ℕ) (hM : 3 ≤ M) (hM30 : M ≤ 30) (m : ℤ) :
    1 / ((M : ℝ) * ((M : ℝ) + 1)) ≤
      |((M.factorial : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n + 2).factorial - 1))) - (m : ℝ)| := by
  have h := ok_all M (Finset.mem_Icc.mpr ⟨hM, hM30⟩)
  simp only [ok, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hl, hh⟩ := x_bounds
  set X := ∑' n : ℕ, (1 : ℝ) / (((n + 2).factorial : ℝ) - 1)
  set k : ℤ := ⌊(M.factorial : ℚ) * S⌋
  have hδ : (0 : ℝ) < 1 / ((M : ℝ) * (M + 1)) := by positivity
  have hMf : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have r1 : ((k : ℚ) : ℝ) + 1 / ((M : ℝ) * (M + 1)) ≤ (M.factorial : ℝ) * S := by
    have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this; exact this
  have r2 : (M.factorial : ℝ) * S + (M.factorial : ℝ) * (4 / (41).factorial) +
      1 / ((M : ℝ) * (M + 1)) ≤ ((k : ℚ) : ℝ) + 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at this; exact this
  push_cast at r1 r2
  have a1 : (M.factorial : ℝ) * S ≤ M.factorial * X := mul_le_mul_of_nonneg_left hl hMf.le
  have a2 : (M.factorial : ℝ) * X ≤ M.factorial * ((S : ℝ) + 4 / (41).factorial) :=
    mul_le_mul_of_nonneg_left hh hMf.le
  rcases le_or_gt m k with hm | hm
  · have : (m : ℝ) ≤ k := by exact_mod_cast hm
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith

end Erdos68Sep

theorem solution (M : ℕ) (hM : 3 ≤ M) (hM30 : M ≤ 30) (m : ℤ) :
    1 / ((M : ℝ) * ((M : ℝ) + 1)) ≤
      |((M.factorial : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n + 2).factorial - 1))) - (m : ℝ)| :=
  Erdos68Sep.sep M hM hM30 m
