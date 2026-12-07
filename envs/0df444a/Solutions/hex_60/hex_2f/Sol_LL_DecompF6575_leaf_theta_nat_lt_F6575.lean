-- Prove2me | solution 1 for LL_DecompF6575.leaf_theta_nat_lt_F6575
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T21:05:24.395481+00:00
-- url     : https://prove2.me/submissions/c00cb34a-16cb-4cb6-b429-ec8292a2cdc2

import Mathlib

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Proves `LL_DecompF6575.leaf_theta_nat_lt_F6575` (`602f7a42-c74f-5f35-80c7-f7ba7c5fa858`):
-- Chebyshev's bound `θ(n) < n` for all integers `1000 ≤ n ≤ 10^4`, using the elementary
-- derivative bound `log ((1 + z) / (1 - z)) ≤ 2*z + z^3` on `z ∈ [0, 1/3]`, `Real.log_two_lt_d9`,
-- and kernel-checked `Nat` binary-tree block verification (`rfl`), zero `sorry`, standard axioms only.

open Real

namespace LL_DecompF6575

namespace ThetaBound10k

/-- Elementary rational upper bound: `log ((1 + z) / (1 - z)) ≤ 2*z + z^3` for `z ∈ [0, 1/3]`. -/
lemma log_div_le_cubic {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 3) :
    Real.log ((1 + z) / (1 - z)) ≤ 2 * z + z ^ 3 := by
  let f : ℝ → ℝ := fun t => 2 * t + t ^ 3 - Real.log (1 + t) + Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (2 + 3 * t ^ 2 - 1 / (1 + t) - 1 / (1 - t)) t := by
    intro t ht
    have h1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h2 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x + x ^ 3) (2 + 3 * t ^ 2) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact ha.add hb
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa [div_eq_mul_inv] using hlin.log h1
    have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - t))) t := by
      have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
      simpa [div_eq_mul_inv] using hlin.log h2
    have hcomb := (hd1.sub hd2).add hd3
    have hval : 2 + 3 * t ^ 2 - 1 / (1 + t) + -(1 / (1 - t)) =
        2 + 3 * t ^ 2 - 1 / (1 + t) - 1 / (1 - t) := by ring
    rwa [hval] at hcomb
  have hcont : ContinuousOn f (Set.Icc 0 (1 / 3)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 3)), 0 ≤ deriv f t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset ht
    rw [(hderiv t ht').deriv]
    have hp1 : (0 : ℝ) < 1 + t := by linarith [ht'.1]
    have hp2 : (0 : ℝ) < 1 - t := by linarith [ht'.2]
    have hprod : (0 : ℝ) < (1 + t) * (1 - t) := mul_pos hp1 hp2
    have hrew : 2 + 3 * t ^ 2 - 1 / (1 + t) - 1 / (1 - t) =
        (t ^ 2 * (1 - 3 * t ^ 2)) / ((1 + t) * (1 - t)) := by
      field_simp
      ring
    rw [hrew]
    apply div_nonneg _ (le_of_lt hprod)
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith [ht'.1, ht'.2]
    nlinarith [sq_nonneg t]
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hcont
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      hnonneg
  have h0le : f 0 ≤ f z := hmono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
  have hf0 : f 0 = 0 := by simp [f]
  have hp1 : (0 : ℝ) < 1 + z := by linarith
  have hp2 : (0 : ℝ) < 1 - z := by linarith
  have hlog : Real.log ((1 + z) / (1 - z)) = Real.log (1 + z) - Real.log (1 - z) :=
    Real.log_div (ne_of_gt hp1) (ne_of_gt hp2)
  linarith [h0le, hf0, hlog]

/-- Fast non-recursive `⌊log₂ n⌋` for `n ≤ 10000`. -/
def floorLog2_10k (n : ℕ) : ℕ :=
  if n < 2 then 0
  else if n < 4 then 1
  else if n < 8 then 2
  else if n < 16 then 3
  else if n < 32 then 4
  else if n < 64 then 5
  else if n < 128 then 6
  else if n < 256 then 7
  else if n < 512 then 8
  else if n < 1024 then 9
  else if n < 2048 then 10
  else if n < 4096 then 11
  else if n < 8192 then 12
  else 13

lemma floorLog2_10k_bounds {n : ℕ} (h1 : 2 ≤ n) (h2 : n ≤ 10000) :
    2 ^ floorLog2_10k n ≤ n ∧ n < 2 * 2 ^ floorLog2_10k n := by
  unfold floorLog2_10k
  by_cases c0 : n < 2
  · omega
  simp only [c0, ↓reduceIte]
  by_cases c1 : n < 4
  · simp only [c1, ↓reduceIte]; omega
  simp only [c1, ↓reduceIte]
  by_cases c2 : n < 8
  · simp only [c2, ↓reduceIte]; omega
  simp only [c2, ↓reduceIte]
  by_cases c3 : n < 16
  · simp only [c3, ↓reduceIte]; omega
  simp only [c3, ↓reduceIte]
  by_cases c4 : n < 32
  · simp only [c4, ↓reduceIte]; omega
  simp only [c4, ↓reduceIte]
  by_cases c5 : n < 64
  · simp only [c5, ↓reduceIte]; omega
  simp only [c5, ↓reduceIte]
  by_cases c6 : n < 128
  · simp only [c6, ↓reduceIte]; omega
  simp only [c6, ↓reduceIte]
  by_cases c7 : n < 256
  · simp only [c7, ↓reduceIte]; omega
  simp only [c7, ↓reduceIte]
  by_cases c8 : n < 512
  · simp only [c8, ↓reduceIte]; omega
  simp only [c8, ↓reduceIte]
  by_cases c9 : n < 1024
  · simp only [c9, ↓reduceIte]; omega
  simp only [c9, ↓reduceIte]
  by_cases c10 : n < 2048
  · simp only [c10, ↓reduceIte]; omega
  simp only [c10, ↓reduceIte]
  by_cases c11 : n < 4096
  · simp only [c11, ↓reduceIte]; omega
  simp only [c11, ↓reduceIte]
  by_cases c12 : n < 8192
  · simp only [c12, ↓reduceIte]; omega
  simp only [c12, ↓reduceIte]; omega

/-- Scaled integer upper bound on `1000 * log n`. -/
def logUpper1000 (n : ℕ) : ℕ :=
  let k := floorLog2_10k n
  let p2 := 2 ^ k
  let a := n - p2
  let b := n + p2
  k * 694 + (2000 * a + b - 1) / b + (1000 * a * a * a + b * b * b - 1) / (b * b * b)

lemma nat_div_ceil_ge (x d : ℕ) (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (((x + d - 1) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have hq : x ≤ ((x + d - 1) / d) * d := by
    have hm : d * ((x + d - 1) / d) + (x + d - 1) % d = x + d - 1 := Nat.div_add_mod (x + d - 1) d
    have hlt : (x + d - 1) % d < d := Nat.mod_lt (x + d - 1) hd
    rw [Nat.mul_comm] at hm
    omega
  exact_mod_cast hq

lemma log_le_logUpper1000 {n : ℕ} (h1 : 2 ≤ n) (h2 : n ≤ 10000) :
    1000 * Real.log (n : ℝ) ≤ (logUpper1000 n : ℝ) := by
  have ⟨hlo, hhi⟩ := floorLog2_10k_bounds h1 h2
  set k := floorLog2_10k n
  set p2 := 2 ^ k
  set a := n - p2
  set b := n + p2
  have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : 0 < b := by omega
  have hb3_pos : 0 < b * b * b := by positivity
  have ha_cast : (a : ℝ) = (n : ℝ) - (p2 : ℝ) := by
    rw [Nat.cast_sub hlo]
  have hb_cast : (b : ℝ) = (n : ℝ) + (p2 : ℝ) := by
    rw [Nat.cast_add]
  let z : ℝ := (a : ℝ) / (b : ℝ)
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hz1 : z ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb_pos) (by norm_num : (0 : ℝ) < 3)]
    have : a * 3 ≤ 1 * b := by omega
    exact_mod_cast this
  have hfrac : (1 + z) / (1 - z) = (n : ℝ) / (p2 : ℝ) := by
    have hbr : (b : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hb_pos)
    have h2p2 : (b : ℝ) - (a : ℝ) = 2 * (p2 : ℝ) := by linarith [ha_cast, hb_cast]
    have h2n : (b : ℝ) + (a : ℝ) = 2 * (n : ℝ) := by linarith [ha_cast, hb_cast]
    dsimp only [z]
    rw [one_add_div hbr, one_sub_div hbr, div_div_div_cancel_right₀ hbr, h2n, h2p2]
    field_simp
  have hlog_split : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (p2 : ℝ)) := by
    have : (n : ℝ) = (p2 : ℝ) * ((n : ℝ) / (p2 : ℝ)) := by field_simp
    conv_lhs => rw [this]
    rw [Real.log_mul (ne_of_gt hp2_pos) (ne_of_gt (div_pos hn_pos hp2_pos))]
    have hp2_eq : (p2 : ℝ) = (2 : ℝ) ^ k := by simp [p2]
    rw [hp2_eq, Real.log_pow]
  have hlog_rem : Real.log ((n : ℝ) / (p2 : ℝ)) ≤ 2 * z + z ^ 3 := by
    rw [← hfrac]; exact log_div_le_cubic hz0 hz1
  have hlog2 : Real.log 2 ≤ 694 / 1000 := by
    have := Real.log_two_lt_d9; linarith
  have hterm1 : (1000 : ℝ) * ((k : ℝ) * Real.log 2) ≤ ((k * 694 : ℕ) : ℝ) := by
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hterm2 : (1000 : ℝ) * (2 * z) ≤ (((2000 * a + b - 1) / b : ℕ) : ℝ) := by
    have h1' : (1000 : ℝ) * (2 * z) = ((2000 * a : ℕ) : ℝ) / (b : ℝ) := by
      dsimp only [z]; push_cast; ring
    rw [h1']
    exact nat_div_ceil_ge (2000 * a) b hb_pos
  have hterm3 : (1000 : ℝ) * z ^ 3 ≤ (((1000 * a * a * a + b * b * b - 1) / (b * b * b) : ℕ) : ℝ) := by
    have h1' : (1000 : ℝ) * z ^ 3 = ((1000 * a * a * a : ℕ) : ℝ) / ((b * b * b : ℕ) : ℝ) := by
      dsimp only [z]; push_cast; ring
    rw [h1']
    exact nat_div_ceil_ge (1000 * a * a * a) (b * b * b) hb3_pos
  have hcast : (logUpper1000 n : ℝ) =
      ((k * 694 : ℕ) : ℝ) +
      (((2000 * a + b - 1) / b : ℕ) : ℝ) +
      (((1000 * a * a * a + b * b * b - 1) / (b * b * b) : ℕ) : ℝ) := by
    unfold logUpper1000
    dsimp only [k, p2, a, b]
    push_cast
    rfl
  rw [hcast, hlog_split]
  linarith [hlog_rem, hterm1, hterm2, hterm3]

/-- Fast wheel-accelerated sound prime filter (exact on `n ≤ 10000` since `101^2 > 10000`). -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def isPrimeCandidate (n : ℕ) : Bool :=
  if n < 2 then false
  else if n % 2 == 0 then n == 2
  else if n % 3 == 0 then n == 3
  else if n % 5 == 0 then n == 5
  else if n % 7 == 0 then n == 7
  else if n ≤ 97 then smallPrimes.elem n
  else smallPrimes.all (fun q => decide (n % q ≠ 0))

lemma isPrimeCandidate_of_prime {p : ℕ} (hp : Nat.Prime p) : isPrimeCandidate p = true := by
  unfold isPrimeCandidate
  have hp2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte]
  have hdvd_eq : ∀ q : ℕ, 2 ≤ q → p % q = 0 → p = q := fun q hq hmod => by
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
    · omega
    · exact h2.symm
  by_cases h2 : p % 2 = 0
  · simp [h2, hdvd_eq 2 (by omega) h2]
  simp only [h2, beq_iff_eq, ↓reduceIte]
  by_cases h3 : p % 3 = 0
  · simp [h3, hdvd_eq 3 (by omega) h3]
  simp only [h3, beq_iff_eq, ↓reduceIte]
  by_cases h5 : p % 5 = 0
  · simp [h5, hdvd_eq 5 (by omega) h5]
  simp only [h5, beq_iff_eq, ↓reduceIte]
  by_cases h7 : p % 7 = 0
  · simp [h7, hdvd_eq 7 (by omega) h7]
  simp only [h7, beq_iff_eq, ↓reduceIte]
  by_cases h97 : p ≤ 97
  · simp only [h97, ↓reduceIte, List.elem_eq_mem, decide_eq_true_eq]
    have hall : ∀ m : Fin 98, 2 ≤ m.val → m.val % 2 ≠ 0 → m.val % 3 ≠ 0 →
        m.val % 5 ≠ 0 → m.val % 7 ≠ 0 → m.val ∈ smallPrimes := by decide
    exact hall ⟨p, by omega⟩ hp.two_le h2 h3 h5 h7
  · simp only [h97, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
    intro q hq hmod
    have hq_all : ∀ q ∈ smallPrimes, 2 ≤ q ∧ q ≤ 97 := by decide
    have hq_bounds := hq_all q hq
    have hpeq := hdvd_eq q hq_bounds.1 hmod
    omega

/-- Prefix sum of `logUpper1000` over prime candidates `< m`. -/
def accBefore : ℕ → ℕ
  | 0 => 0
  | n + 1 => accBefore n + if isPrimeCandidate n then logUpper1000 n else 0

lemma accBefore_eq_sum (m : ℕ) :
    accBefore m = ∑ k ∈ Finset.range m, if isPrimeCandidate k then logUpper1000 k else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, accBefore, ih]

/-- Binary-tree step evaluator over `[start, start + 2^d)` (recursion depth `d`). -/
def stepTree : ℕ → ℕ → ℕ → Option ℕ
  | 0, start, acc =>
      let acc' := acc + if isPrimeCandidate start then logUpper1000 start else 0
      if decide (1000 ≤ start) && decide (start ≤ 10000) && !decide (acc' < 1000 * start) then none
      else some acc'
  | d + 1, start, acc =>
      match stepTree d start acc with
      | none => none
      | some mid => stepTree d (start + 2 ^ d) mid

lemma stepTree_spec (d : ℕ) :
    ∀ (s a1 : ℕ), stepTree d s (accBefore s) = some a1 →
      accBefore (s + 2 ^ d) = a1 ∧
      ∀ n, s ≤ n → n < s + 2 ^ d → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
  induction d with
  | zero =>
    intro s a1 h
    unfold stepTree at h
    dsimp only at h
    change (if decide (1000 ≤ s) && decide (s ≤ 10000) && !decide (accBefore (s + 1) < 1000 * s)
            then none else some (accBefore (s + 1))) = some a1 at h
    by_cases hbad : (decide (1000 ≤ s) && decide (s ≤ 10000) && !decide (accBefore (s + 1) < 1000 * s)) = true
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      refine ⟨h, fun n h1 h2 hlo hhi => ?_⟩
      have hns : n = s := by omega
      subst hns
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_and, not_not] at hbad
      exact hbad ⟨hlo, hhi⟩
  | succ d ih =>
    intro s a1 h
    unfold stepTree at h
    cases h1 : stepTree d s (accBefore s) with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      obtain ⟨hmid, hfor1⟩ := ih s mid h1
      rw [← hmid] at h
      obtain ⟨hend, hfor2⟩ := ih (s + 2 ^ d) a1 h
      have hpow : s + 2 ^ (d + 1) = s + 2 ^ d + 2 ^ d := by ring
      refine ⟨by rw [hpow]; exact hend, fun n hlo hhi hn1 hn2 => ?_⟩
      by_cases hlt : n < s + 2 ^ d
      · exact hfor1 n hlo hlt hn1 hn2
      · exact hfor2 n (by omega) (by omega) hn1 hn2

private lemma chk_b_0 : stepTree 7 0 0 = some 112165 := rfl
private lemma chk_b_1 : stepTree 7 128 112165 = some 232606 := rfl
private lemma chk_b_2 : stepTree 7 256 232606 = some 359465 := rfl
private lemma chk_b_3 : stepTree 7 384 359465 = some 487984 := rfl
private lemma chk_b_4 : stepTree 7 512 487984 = some 602646 := rfl
private lemma chk_b_5 : stepTree 7 640 602646 = some 733789 := rfl
private lemma chk_b_6 : stepTree 7 768 733789 = some 861818 := rfl
private lemma chk_b_7 : stepTree 7 896 861818 = some 985839 := rfl
private lemma chk_b_8 : stepTree 7 1024 985839 = some 1111787 := rfl
private lemma chk_b_9 : stepTree 7 1152 1111787 = some 1232693 := rfl
private lemma chk_b_10 : stepTree 7 1280 1232693 = some 1340710 := rfl
private lemma chk_b_11 : stepTree 7 1408 1340710 = some 1486751 := rfl
private lemma chk_b_12 : stepTree 7 1536 1486751 = some 1627140 := rfl
private lemma chk_b_13 : stepTree 7 1664 1627140 = some 1754156 := rfl
private lemma chk_b_14 : stepTree 7 1792 1754156 = some 1867362 := rfl
private lemma chk_b_15 : stepTree 7 1920 1867362 = some 1989189 := rfl
private lemma chk_b_16 : stepTree 7 2048 1989189 = some 2119483 := rfl
private lemma chk_b_17 : stepTree 7 2176 2119483 = some 2243135 := rfl
private lemma chk_b_18 : stepTree 7 2304 2243135 = some 2383184 := rfl
private lemma chk_b_19 : stepTree 7 2432 2383184 = some 2500701 := rfl
private lemma chk_b_20 : stepTree 7 2560 2500701 = some 2619038 := rfl
private lemma chk_b_21 : stepTree 7 2688 2619038 = some 2769688 := rfl
private lemma chk_b_22 : stepTree 7 2816 2769688 = some 2889337 := rfl
private lemma chk_b_23 : stepTree 7 2944 2889337 = some 3009659 := rfl
private lemma chk_b_24 : stepTree 7 3072 3009659 = some 3114500 := rfl
private lemma chk_b_25 : stepTree 7 3200 3114500 = some 3244176 := rfl
private lemma chk_b_26 : stepTree 7 3328 3244176 = some 3358136 := rfl
private lemma chk_b_27 : stepTree 7 3456 3358136 = some 3521780 := rfl
private lemma chk_b_28 : stepTree 7 3584 3521780 = some 3653305 := rfl
private lemma chk_b_29 : stepTree 7 3712 3653305 = some 3768865 := rfl
private lemma chk_b_30 : stepTree 7 3840 3768865 = some 3909774 := rfl
private lemma chk_b_31 : stepTree 7 3968 3909774 = some 4034634 := rfl
private lemma chk_b_32 : stepTree 7 4096 4034634 = some 4151461 := rfl
private lemma chk_b_33 : stepTree 7 4224 4151461 = some 4285435 := rfl
private lemma chk_b_34 : stepTree 7 4352 4285435 = some 4394692 := rfl
private lemma chk_b_35 : stepTree 7 4480 4394692 = some 4529607 := rfl
private lemma chk_b_36 : stepTree 7 4608 4529607 = some 4664993 := rfl
private lemma chk_b_37 : stepTree 7 4736 4664993 = some 4766841 := rfl
private lemma chk_b_38 : stepTree 7 4864 4766841 = some 4903079 := rfl
private lemma chk_b_39 : stepTree 7 4992 4903079 = some 5056796 := rfl
private lemma chk_b_40 : stepTree 7 5120 5056796 = some 5159601 := rfl
private lemma chk_b_41 : stepTree 7 5248 5159601 = some 5254074 := rfl
private lemma chk_b_42 : stepTree 7 5376 5254074 = some 5417729 := rfl
private lemma chk_b_43 : stepTree 7 5504 5417729 = some 5521346 := rfl
private lemma chk_b_44 : stepTree 7 5632 5521346 = some 5677205 := rfl
private lemma chk_b_45 : stepTree 7 5760 5677205 = some 5833522 := rfl
private lemma chk_b_46 : stepTree 7 5888 5833522 = some 5920571 := rfl
private lemma chk_b_47 : stepTree 7 6016 5920571 = some 6060203 := rfl
private lemma chk_b_48 : stepTree 7 6144 6060203 = some 6191442 := rfl
private lemma chk_b_49 : stepTree 7 6272 6191442 = some 6349281 := rfl
private lemma chk_b_50 : stepTree 7 6400 6349281 = some 6428381 := rfl
private lemma chk_b_51 : stepTree 7 6528 6428381 = some 6551684 := rfl
private lemma chk_b_52 : stepTree 7 6656 6551684 = some 6692927 := rfl
private lemma chk_b_53 : stepTree 7 6784 6692927 = some 6834497 := rfl
private lemma chk_b_54 : stepTree 7 6912 6834497 = some 6976383 := rfl
private lemma chk_b_55 : stepTree 7 7040 6976383 = some 7074125 := rfl
private lemma chk_b_56 : stepTree 7 7168 7074125 = some 7189859 := rfl
private lemma chk_b_57 : stepTree 7 7296 7189859 = some 7296902 := rfl
private lemma chk_b_58 : stepTree 7 7424 7296902 = some 7448902 := rfl
private lemma chk_b_59 : stepTree 7 7552 7448902 = some 7583248 := rfl
private lemma chk_b_60 : stepTree 7 7680 7583248 = some 7708863 := rfl
private lemma chk_b_61 : stepTree 7 7808 7708863 = some 7843742 := rfl
private lemma chk_b_62 : stepTree 7 7936 7843742 = some 7942826 := rfl
private lemma chk_b_63 : stepTree 7 8064 7942826 = some 8078191 := rfl
private lemma chk_b_64 : stepTree 7 8192 8078191 = some 8222704 := rfl
private lemma chk_b_65 : stepTree 7 8320 8222704 = some 8340330 := rfl
private lemma chk_b_66 : stepTree 7 8448 8340330 = some 8440025 := rfl
private lemma chk_b_67 : stepTree 7 8576 8440025 = some 8585262 := rfl
private lemma chk_b_68 : stepTree 7 8704 8585262 = some 8730720 := rfl
private lemma chk_b_69 : stepTree 7 8832 8730720 = some 8849089 := rfl
private lemma chk_b_70 : stepTree 7 8960 8849089 = some 8976758 := rfl
private lemma chk_b_71 : stepTree 7 9088 8976758 = some 9113775 := rfl
private lemma chk_b_72 : stepTree 7 9216 9113775 = some 9251006 := rfl
private lemma chk_b_73 : stepTree 7 9344 9251006 = some 9397607 := rfl
private lemma chk_b_74 : stepTree 7 9472 9397607 = some 9498516 := rfl
private lemma chk_b_75 : stepTree 7 9600 9498516 = some 9636331 := rfl
private lemma chk_b_76 : stepTree 7 9728 9636331 = some 9783549 := rfl
private lemma chk_b_77 : stepTree 7 9856 9783549 = some 9912538 := rfl
private lemma chk_b_78 : stepTree 7 9984 9912538 = some 10032522 := rfl

lemma accBefore_lt_1000n {n : ℕ} (h1 : 1000 ≤ n) (h2 : n ≤ 10000) :
    accBefore (n + 1) < 1000 * n := by
  have b0 : accBefore 128 = 112165 ∧ ∀ n, 0 ≤ n → n < 128 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n :=
    stepTree_spec 7 0 112165 chk_b_0
  have b1 : accBefore 256 = 232606 ∧ ∀ n, 128 ≤ n → n < 256 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 128 (accBefore 128) = some 232606 := by rw [b0.1]; exact chk_b_1
    exact stepTree_spec 7 128 232606 hst
  have b2 : accBefore 384 = 359465 ∧ ∀ n, 256 ≤ n → n < 384 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 256 (accBefore 256) = some 359465 := by rw [b1.1]; exact chk_b_2
    exact stepTree_spec 7 256 359465 hst
  have b3 : accBefore 512 = 487984 ∧ ∀ n, 384 ≤ n → n < 512 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 384 (accBefore 384) = some 487984 := by rw [b2.1]; exact chk_b_3
    exact stepTree_spec 7 384 487984 hst
  have b4 : accBefore 640 = 602646 ∧ ∀ n, 512 ≤ n → n < 640 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 512 (accBefore 512) = some 602646 := by rw [b3.1]; exact chk_b_4
    exact stepTree_spec 7 512 602646 hst
  have b5 : accBefore 768 = 733789 ∧ ∀ n, 640 ≤ n → n < 768 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 640 (accBefore 640) = some 733789 := by rw [b4.1]; exact chk_b_5
    exact stepTree_spec 7 640 733789 hst
  have b6 : accBefore 896 = 861818 ∧ ∀ n, 768 ≤ n → n < 896 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 768 (accBefore 768) = some 861818 := by rw [b5.1]; exact chk_b_6
    exact stepTree_spec 7 768 861818 hst
  have b7 : accBefore 1024 = 985839 ∧ ∀ n, 896 ≤ n → n < 1024 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 896 (accBefore 896) = some 985839 := by rw [b6.1]; exact chk_b_7
    exact stepTree_spec 7 896 985839 hst
  have b8 : accBefore 1152 = 1111787 ∧ ∀ n, 1024 ≤ n → n < 1152 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1024 (accBefore 1024) = some 1111787 := by rw [b7.1]; exact chk_b_8
    exact stepTree_spec 7 1024 1111787 hst
  have b9 : accBefore 1280 = 1232693 ∧ ∀ n, 1152 ≤ n → n < 1280 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1152 (accBefore 1152) = some 1232693 := by rw [b8.1]; exact chk_b_9
    exact stepTree_spec 7 1152 1232693 hst
  have b10 : accBefore 1408 = 1340710 ∧ ∀ n, 1280 ≤ n → n < 1408 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1280 (accBefore 1280) = some 1340710 := by rw [b9.1]; exact chk_b_10
    exact stepTree_spec 7 1280 1340710 hst
  have b11 : accBefore 1536 = 1486751 ∧ ∀ n, 1408 ≤ n → n < 1536 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1408 (accBefore 1408) = some 1486751 := by rw [b10.1]; exact chk_b_11
    exact stepTree_spec 7 1408 1486751 hst
  have b12 : accBefore 1664 = 1627140 ∧ ∀ n, 1536 ≤ n → n < 1664 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1536 (accBefore 1536) = some 1627140 := by rw [b11.1]; exact chk_b_12
    exact stepTree_spec 7 1536 1627140 hst
  have b13 : accBefore 1792 = 1754156 ∧ ∀ n, 1664 ≤ n → n < 1792 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1664 (accBefore 1664) = some 1754156 := by rw [b12.1]; exact chk_b_13
    exact stepTree_spec 7 1664 1754156 hst
  have b14 : accBefore 1920 = 1867362 ∧ ∀ n, 1792 ≤ n → n < 1920 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1792 (accBefore 1792) = some 1867362 := by rw [b13.1]; exact chk_b_14
    exact stepTree_spec 7 1792 1867362 hst
  have b15 : accBefore 2048 = 1989189 ∧ ∀ n, 1920 ≤ n → n < 2048 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 1920 (accBefore 1920) = some 1989189 := by rw [b14.1]; exact chk_b_15
    exact stepTree_spec 7 1920 1989189 hst
  have b16 : accBefore 2176 = 2119483 ∧ ∀ n, 2048 ≤ n → n < 2176 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2048 (accBefore 2048) = some 2119483 := by rw [b15.1]; exact chk_b_16
    exact stepTree_spec 7 2048 2119483 hst
  have b17 : accBefore 2304 = 2243135 ∧ ∀ n, 2176 ≤ n → n < 2304 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2176 (accBefore 2176) = some 2243135 := by rw [b16.1]; exact chk_b_17
    exact stepTree_spec 7 2176 2243135 hst
  have b18 : accBefore 2432 = 2383184 ∧ ∀ n, 2304 ≤ n → n < 2432 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2304 (accBefore 2304) = some 2383184 := by rw [b17.1]; exact chk_b_18
    exact stepTree_spec 7 2304 2383184 hst
  have b19 : accBefore 2560 = 2500701 ∧ ∀ n, 2432 ≤ n → n < 2560 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2432 (accBefore 2432) = some 2500701 := by rw [b18.1]; exact chk_b_19
    exact stepTree_spec 7 2432 2500701 hst
  have b20 : accBefore 2688 = 2619038 ∧ ∀ n, 2560 ≤ n → n < 2688 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2560 (accBefore 2560) = some 2619038 := by rw [b19.1]; exact chk_b_20
    exact stepTree_spec 7 2560 2619038 hst
  have b21 : accBefore 2816 = 2769688 ∧ ∀ n, 2688 ≤ n → n < 2816 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2688 (accBefore 2688) = some 2769688 := by rw [b20.1]; exact chk_b_21
    exact stepTree_spec 7 2688 2769688 hst
  have b22 : accBefore 2944 = 2889337 ∧ ∀ n, 2816 ≤ n → n < 2944 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2816 (accBefore 2816) = some 2889337 := by rw [b21.1]; exact chk_b_22
    exact stepTree_spec 7 2816 2889337 hst
  have b23 : accBefore 3072 = 3009659 ∧ ∀ n, 2944 ≤ n → n < 3072 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 2944 (accBefore 2944) = some 3009659 := by rw [b22.1]; exact chk_b_23
    exact stepTree_spec 7 2944 3009659 hst
  have b24 : accBefore 3200 = 3114500 ∧ ∀ n, 3072 ≤ n → n < 3200 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3072 (accBefore 3072) = some 3114500 := by rw [b23.1]; exact chk_b_24
    exact stepTree_spec 7 3072 3114500 hst
  have b25 : accBefore 3328 = 3244176 ∧ ∀ n, 3200 ≤ n → n < 3328 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3200 (accBefore 3200) = some 3244176 := by rw [b24.1]; exact chk_b_25
    exact stepTree_spec 7 3200 3244176 hst
  have b26 : accBefore 3456 = 3358136 ∧ ∀ n, 3328 ≤ n → n < 3456 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3328 (accBefore 3328) = some 3358136 := by rw [b25.1]; exact chk_b_26
    exact stepTree_spec 7 3328 3358136 hst
  have b27 : accBefore 3584 = 3521780 ∧ ∀ n, 3456 ≤ n → n < 3584 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3456 (accBefore 3456) = some 3521780 := by rw [b26.1]; exact chk_b_27
    exact stepTree_spec 7 3456 3521780 hst
  have b28 : accBefore 3712 = 3653305 ∧ ∀ n, 3584 ≤ n → n < 3712 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3584 (accBefore 3584) = some 3653305 := by rw [b27.1]; exact chk_b_28
    exact stepTree_spec 7 3584 3653305 hst
  have b29 : accBefore 3840 = 3768865 ∧ ∀ n, 3712 ≤ n → n < 3840 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3712 (accBefore 3712) = some 3768865 := by rw [b28.1]; exact chk_b_29
    exact stepTree_spec 7 3712 3768865 hst
  have b30 : accBefore 3968 = 3909774 ∧ ∀ n, 3840 ≤ n → n < 3968 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3840 (accBefore 3840) = some 3909774 := by rw [b29.1]; exact chk_b_30
    exact stepTree_spec 7 3840 3909774 hst
  have b31 : accBefore 4096 = 4034634 ∧ ∀ n, 3968 ≤ n → n < 4096 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 3968 (accBefore 3968) = some 4034634 := by rw [b30.1]; exact chk_b_31
    exact stepTree_spec 7 3968 4034634 hst
  have b32 : accBefore 4224 = 4151461 ∧ ∀ n, 4096 ≤ n → n < 4224 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4096 (accBefore 4096) = some 4151461 := by rw [b31.1]; exact chk_b_32
    exact stepTree_spec 7 4096 4151461 hst
  have b33 : accBefore 4352 = 4285435 ∧ ∀ n, 4224 ≤ n → n < 4352 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4224 (accBefore 4224) = some 4285435 := by rw [b32.1]; exact chk_b_33
    exact stepTree_spec 7 4224 4285435 hst
  have b34 : accBefore 4480 = 4394692 ∧ ∀ n, 4352 ≤ n → n < 4480 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4352 (accBefore 4352) = some 4394692 := by rw [b33.1]; exact chk_b_34
    exact stepTree_spec 7 4352 4394692 hst
  have b35 : accBefore 4608 = 4529607 ∧ ∀ n, 4480 ≤ n → n < 4608 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4480 (accBefore 4480) = some 4529607 := by rw [b34.1]; exact chk_b_35
    exact stepTree_spec 7 4480 4529607 hst
  have b36 : accBefore 4736 = 4664993 ∧ ∀ n, 4608 ≤ n → n < 4736 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4608 (accBefore 4608) = some 4664993 := by rw [b35.1]; exact chk_b_36
    exact stepTree_spec 7 4608 4664993 hst
  have b37 : accBefore 4864 = 4766841 ∧ ∀ n, 4736 ≤ n → n < 4864 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4736 (accBefore 4736) = some 4766841 := by rw [b36.1]; exact chk_b_37
    exact stepTree_spec 7 4736 4766841 hst
  have b38 : accBefore 4992 = 4903079 ∧ ∀ n, 4864 ≤ n → n < 4992 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4864 (accBefore 4864) = some 4903079 := by rw [b37.1]; exact chk_b_38
    exact stepTree_spec 7 4864 4903079 hst
  have b39 : accBefore 5120 = 5056796 ∧ ∀ n, 4992 ≤ n → n < 5120 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 4992 (accBefore 4992) = some 5056796 := by rw [b38.1]; exact chk_b_39
    exact stepTree_spec 7 4992 5056796 hst
  have b40 : accBefore 5248 = 5159601 ∧ ∀ n, 5120 ≤ n → n < 5248 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5120 (accBefore 5120) = some 5159601 := by rw [b39.1]; exact chk_b_40
    exact stepTree_spec 7 5120 5159601 hst
  have b41 : accBefore 5376 = 5254074 ∧ ∀ n, 5248 ≤ n → n < 5376 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5248 (accBefore 5248) = some 5254074 := by rw [b40.1]; exact chk_b_41
    exact stepTree_spec 7 5248 5254074 hst
  have b42 : accBefore 5504 = 5417729 ∧ ∀ n, 5376 ≤ n → n < 5504 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5376 (accBefore 5376) = some 5417729 := by rw [b41.1]; exact chk_b_42
    exact stepTree_spec 7 5376 5417729 hst
  have b43 : accBefore 5632 = 5521346 ∧ ∀ n, 5504 ≤ n → n < 5632 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5504 (accBefore 5504) = some 5521346 := by rw [b42.1]; exact chk_b_43
    exact stepTree_spec 7 5504 5521346 hst
  have b44 : accBefore 5760 = 5677205 ∧ ∀ n, 5632 ≤ n → n < 5760 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5632 (accBefore 5632) = some 5677205 := by rw [b43.1]; exact chk_b_44
    exact stepTree_spec 7 5632 5677205 hst
  have b45 : accBefore 5888 = 5833522 ∧ ∀ n, 5760 ≤ n → n < 5888 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5760 (accBefore 5760) = some 5833522 := by rw [b44.1]; exact chk_b_45
    exact stepTree_spec 7 5760 5833522 hst
  have b46 : accBefore 6016 = 5920571 ∧ ∀ n, 5888 ≤ n → n < 6016 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 5888 (accBefore 5888) = some 5920571 := by rw [b45.1]; exact chk_b_46
    exact stepTree_spec 7 5888 5920571 hst
  have b47 : accBefore 6144 = 6060203 ∧ ∀ n, 6016 ≤ n → n < 6144 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6016 (accBefore 6016) = some 6060203 := by rw [b46.1]; exact chk_b_47
    exact stepTree_spec 7 6016 6060203 hst
  have b48 : accBefore 6272 = 6191442 ∧ ∀ n, 6144 ≤ n → n < 6272 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6144 (accBefore 6144) = some 6191442 := by rw [b47.1]; exact chk_b_48
    exact stepTree_spec 7 6144 6191442 hst
  have b49 : accBefore 6400 = 6349281 ∧ ∀ n, 6272 ≤ n → n < 6400 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6272 (accBefore 6272) = some 6349281 := by rw [b48.1]; exact chk_b_49
    exact stepTree_spec 7 6272 6349281 hst
  have b50 : accBefore 6528 = 6428381 ∧ ∀ n, 6400 ≤ n → n < 6528 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6400 (accBefore 6400) = some 6428381 := by rw [b49.1]; exact chk_b_50
    exact stepTree_spec 7 6400 6428381 hst
  have b51 : accBefore 6656 = 6551684 ∧ ∀ n, 6528 ≤ n → n < 6656 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6528 (accBefore 6528) = some 6551684 := by rw [b50.1]; exact chk_b_51
    exact stepTree_spec 7 6528 6551684 hst
  have b52 : accBefore 6784 = 6692927 ∧ ∀ n, 6656 ≤ n → n < 6784 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6656 (accBefore 6656) = some 6692927 := by rw [b51.1]; exact chk_b_52
    exact stepTree_spec 7 6656 6692927 hst
  have b53 : accBefore 6912 = 6834497 ∧ ∀ n, 6784 ≤ n → n < 6912 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6784 (accBefore 6784) = some 6834497 := by rw [b52.1]; exact chk_b_53
    exact stepTree_spec 7 6784 6834497 hst
  have b54 : accBefore 7040 = 6976383 ∧ ∀ n, 6912 ≤ n → n < 7040 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 6912 (accBefore 6912) = some 6976383 := by rw [b53.1]; exact chk_b_54
    exact stepTree_spec 7 6912 6976383 hst
  have b55 : accBefore 7168 = 7074125 ∧ ∀ n, 7040 ≤ n → n < 7168 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7040 (accBefore 7040) = some 7074125 := by rw [b54.1]; exact chk_b_55
    exact stepTree_spec 7 7040 7074125 hst
  have b56 : accBefore 7296 = 7189859 ∧ ∀ n, 7168 ≤ n → n < 7296 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7168 (accBefore 7168) = some 7189859 := by rw [b55.1]; exact chk_b_56
    exact stepTree_spec 7 7168 7189859 hst
  have b57 : accBefore 7424 = 7296902 ∧ ∀ n, 7296 ≤ n → n < 7424 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7296 (accBefore 7296) = some 7296902 := by rw [b56.1]; exact chk_b_57
    exact stepTree_spec 7 7296 7296902 hst
  have b58 : accBefore 7552 = 7448902 ∧ ∀ n, 7424 ≤ n → n < 7552 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7424 (accBefore 7424) = some 7448902 := by rw [b57.1]; exact chk_b_58
    exact stepTree_spec 7 7424 7448902 hst
  have b59 : accBefore 7680 = 7583248 ∧ ∀ n, 7552 ≤ n → n < 7680 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7552 (accBefore 7552) = some 7583248 := by rw [b58.1]; exact chk_b_59
    exact stepTree_spec 7 7552 7583248 hst
  have b60 : accBefore 7808 = 7708863 ∧ ∀ n, 7680 ≤ n → n < 7808 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7680 (accBefore 7680) = some 7708863 := by rw [b59.1]; exact chk_b_60
    exact stepTree_spec 7 7680 7708863 hst
  have b61 : accBefore 7936 = 7843742 ∧ ∀ n, 7808 ≤ n → n < 7936 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7808 (accBefore 7808) = some 7843742 := by rw [b60.1]; exact chk_b_61
    exact stepTree_spec 7 7808 7843742 hst
  have b62 : accBefore 8064 = 7942826 ∧ ∀ n, 7936 ≤ n → n < 8064 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 7936 (accBefore 7936) = some 7942826 := by rw [b61.1]; exact chk_b_62
    exact stepTree_spec 7 7936 7942826 hst
  have b63 : accBefore 8192 = 8078191 ∧ ∀ n, 8064 ≤ n → n < 8192 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8064 (accBefore 8064) = some 8078191 := by rw [b62.1]; exact chk_b_63
    exact stepTree_spec 7 8064 8078191 hst
  have b64 : accBefore 8320 = 8222704 ∧ ∀ n, 8192 ≤ n → n < 8320 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8192 (accBefore 8192) = some 8222704 := by rw [b63.1]; exact chk_b_64
    exact stepTree_spec 7 8192 8222704 hst
  have b65 : accBefore 8448 = 8340330 ∧ ∀ n, 8320 ≤ n → n < 8448 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8320 (accBefore 8320) = some 8340330 := by rw [b64.1]; exact chk_b_65
    exact stepTree_spec 7 8320 8340330 hst
  have b66 : accBefore 8576 = 8440025 ∧ ∀ n, 8448 ≤ n → n < 8576 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8448 (accBefore 8448) = some 8440025 := by rw [b65.1]; exact chk_b_66
    exact stepTree_spec 7 8448 8440025 hst
  have b67 : accBefore 8704 = 8585262 ∧ ∀ n, 8576 ≤ n → n < 8704 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8576 (accBefore 8576) = some 8585262 := by rw [b66.1]; exact chk_b_67
    exact stepTree_spec 7 8576 8585262 hst
  have b68 : accBefore 8832 = 8730720 ∧ ∀ n, 8704 ≤ n → n < 8832 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8704 (accBefore 8704) = some 8730720 := by rw [b67.1]; exact chk_b_68
    exact stepTree_spec 7 8704 8730720 hst
  have b69 : accBefore 8960 = 8849089 ∧ ∀ n, 8832 ≤ n → n < 8960 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8832 (accBefore 8832) = some 8849089 := by rw [b68.1]; exact chk_b_69
    exact stepTree_spec 7 8832 8849089 hst
  have b70 : accBefore 9088 = 8976758 ∧ ∀ n, 8960 ≤ n → n < 9088 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 8960 (accBefore 8960) = some 8976758 := by rw [b69.1]; exact chk_b_70
    exact stepTree_spec 7 8960 8976758 hst
  have b71 : accBefore 9216 = 9113775 ∧ ∀ n, 9088 ≤ n → n < 9216 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9088 (accBefore 9088) = some 9113775 := by rw [b70.1]; exact chk_b_71
    exact stepTree_spec 7 9088 9113775 hst
  have b72 : accBefore 9344 = 9251006 ∧ ∀ n, 9216 ≤ n → n < 9344 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9216 (accBefore 9216) = some 9251006 := by rw [b71.1]; exact chk_b_72
    exact stepTree_spec 7 9216 9251006 hst
  have b73 : accBefore 9472 = 9397607 ∧ ∀ n, 9344 ≤ n → n < 9472 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9344 (accBefore 9344) = some 9397607 := by rw [b72.1]; exact chk_b_73
    exact stepTree_spec 7 9344 9397607 hst
  have b74 : accBefore 9600 = 9498516 ∧ ∀ n, 9472 ≤ n → n < 9600 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9472 (accBefore 9472) = some 9498516 := by rw [b73.1]; exact chk_b_74
    exact stepTree_spec 7 9472 9498516 hst
  have b75 : accBefore 9728 = 9636331 ∧ ∀ n, 9600 ≤ n → n < 9728 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9600 (accBefore 9600) = some 9636331 := by rw [b74.1]; exact chk_b_75
    exact stepTree_spec 7 9600 9636331 hst
  have b76 : accBefore 9856 = 9783549 ∧ ∀ n, 9728 ≤ n → n < 9856 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9728 (accBefore 9728) = some 9783549 := by rw [b75.1]; exact chk_b_76
    exact stepTree_spec 7 9728 9783549 hst
  have b77 : accBefore 9984 = 9912538 ∧ ∀ n, 9856 ≤ n → n < 9984 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9856 (accBefore 9856) = some 9912538 := by rw [b76.1]; exact chk_b_77
    exact stepTree_spec 7 9856 9912538 hst
  have b78 : accBefore 10112 = 10032522 ∧ ∀ n, 9984 ≤ n → n < 10112 → 1000 ≤ n → n ≤ 10000 → accBefore (n + 1) < 1000 * n := by
    have hst : stepTree 7 9984 (accBefore 9984) = some 10032522 := by rw [b77.1]; exact chk_b_78
    exact stepTree_spec 7 9984 10032522 hst
  if hlt : n < 5120 then (if hlt : n < 2560 then (if hlt : n < 1280 then (if hlt : n < 640 then (if hlt : n < 384 then (if hlt : n < 256 then (if hlt : n < 128 then (exact b0.2 n (by omega) (by omega) h1 h2) else (exact b1.2 n (by omega) (by omega) h1 h2)) else (exact b2.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 512 then (exact b3.2 n (by omega) (by omega) h1 h2) else (exact b4.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 1024 then (if hlt : n < 896 then (if hlt : n < 768 then (exact b5.2 n (by omega) (by omega) h1 h2) else (exact b6.2 n (by omega) (by omega) h1 h2)) else (exact b7.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 1152 then (exact b8.2 n (by omega) (by omega) h1 h2) else (exact b9.2 n (by omega) (by omega) h1 h2)))) else (if hlt : n < 1920 then (if hlt : n < 1664 then (if hlt : n < 1536 then (if hlt : n < 1408 then (exact b10.2 n (by omega) (by omega) h1 h2) else (exact b11.2 n (by omega) (by omega) h1 h2)) else (exact b12.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 1792 then (exact b13.2 n (by omega) (by omega) h1 h2) else (exact b14.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 2304 then (if hlt : n < 2176 then (if hlt : n < 2048 then (exact b15.2 n (by omega) (by omega) h1 h2) else (exact b16.2 n (by omega) (by omega) h1 h2)) else (exact b17.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 2432 then (exact b18.2 n (by omega) (by omega) h1 h2) else (exact b19.2 n (by omega) (by omega) h1 h2))))) else (if hlt : n < 3840 then (if hlt : n < 3200 then (if hlt : n < 2944 then (if hlt : n < 2816 then (if hlt : n < 2688 then (exact b20.2 n (by omega) (by omega) h1 h2) else (exact b21.2 n (by omega) (by omega) h1 h2)) else (exact b22.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 3072 then (exact b23.2 n (by omega) (by omega) h1 h2) else (exact b24.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 3584 then (if hlt : n < 3456 then (if hlt : n < 3328 then (exact b25.2 n (by omega) (by omega) h1 h2) else (exact b26.2 n (by omega) (by omega) h1 h2)) else (exact b27.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 3712 then (exact b28.2 n (by omega) (by omega) h1 h2) else (exact b29.2 n (by omega) (by omega) h1 h2)))) else (if hlt : n < 4480 then (if hlt : n < 4224 then (if hlt : n < 4096 then (if hlt : n < 3968 then (exact b30.2 n (by omega) (by omega) h1 h2) else (exact b31.2 n (by omega) (by omega) h1 h2)) else (exact b32.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 4352 then (exact b33.2 n (by omega) (by omega) h1 h2) else (exact b34.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 4864 then (if hlt : n < 4736 then (if hlt : n < 4608 then (exact b35.2 n (by omega) (by omega) h1 h2) else (exact b36.2 n (by omega) (by omega) h1 h2)) else (exact b37.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 4992 then (exact b38.2 n (by omega) (by omega) h1 h2) else (exact b39.2 n (by omega) (by omega) h1 h2)))))) else (if hlt : n < 7680 then (if hlt : n < 6400 then (if hlt : n < 5760 then (if hlt : n < 5504 then (if hlt : n < 5376 then (if hlt : n < 5248 then (exact b40.2 n (by omega) (by omega) h1 h2) else (exact b41.2 n (by omega) (by omega) h1 h2)) else (exact b42.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 5632 then (exact b43.2 n (by omega) (by omega) h1 h2) else (exact b44.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 6144 then (if hlt : n < 6016 then (if hlt : n < 5888 then (exact b45.2 n (by omega) (by omega) h1 h2) else (exact b46.2 n (by omega) (by omega) h1 h2)) else (exact b47.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 6272 then (exact b48.2 n (by omega) (by omega) h1 h2) else (exact b49.2 n (by omega) (by omega) h1 h2)))) else (if hlt : n < 7040 then (if hlt : n < 6784 then (if hlt : n < 6656 then (if hlt : n < 6528 then (exact b50.2 n (by omega) (by omega) h1 h2) else (exact b51.2 n (by omega) (by omega) h1 h2)) else (exact b52.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 6912 then (exact b53.2 n (by omega) (by omega) h1 h2) else (exact b54.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 7424 then (if hlt : n < 7296 then (if hlt : n < 7168 then (exact b55.2 n (by omega) (by omega) h1 h2) else (exact b56.2 n (by omega) (by omega) h1 h2)) else (exact b57.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 7552 then (exact b58.2 n (by omega) (by omega) h1 h2) else (exact b59.2 n (by omega) (by omega) h1 h2))))) else (if hlt : n < 8960 then (if hlt : n < 8320 then (if hlt : n < 8064 then (if hlt : n < 7936 then (if hlt : n < 7808 then (exact b60.2 n (by omega) (by omega) h1 h2) else (exact b61.2 n (by omega) (by omega) h1 h2)) else (exact b62.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 8192 then (exact b63.2 n (by omega) (by omega) h1 h2) else (exact b64.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 8704 then (if hlt : n < 8576 then (if hlt : n < 8448 then (exact b65.2 n (by omega) (by omega) h1 h2) else (exact b66.2 n (by omega) (by omega) h1 h2)) else (exact b67.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 8832 then (exact b68.2 n (by omega) (by omega) h1 h2) else (exact b69.2 n (by omega) (by omega) h1 h2)))) else (if hlt : n < 9600 then (if hlt : n < 9344 then (if hlt : n < 9216 then (if hlt : n < 9088 then (exact b70.2 n (by omega) (by omega) h1 h2) else (exact b71.2 n (by omega) (by omega) h1 h2)) else (exact b72.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 9472 then (exact b73.2 n (by omega) (by omega) h1 h2) else (exact b74.2 n (by omega) (by omega) h1 h2))) else (if hlt : n < 9856 then (if hlt : n < 9728 then (exact b75.2 n (by omega) (by omega) h1 h2) else (exact b76.2 n (by omega) (by omega) h1 h2)) else (if hlt : n < 9984 then (exact b77.2 n (by omega) (by omega) h1 h2) else (exact b78.2 n (by omega) (by omega) h1 h2))))))

lemma theta_le_accBefore {n : ℕ} (h2 : n ≤ 10000) :
    1000 * Chebyshev.theta (n : ℝ) ≤ (accBefore (n + 1) : ℝ) := by
  rw [accBefore_eq_sum, Nat.cast_sum]
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Finset.mul_sum]
  calc ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, 1000 * Real.log (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
          ((if isPrimeCandidate p then logUpper1000 p else 0 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hcand := isPrimeCandidate_of_prime hp.2
        simp only [hcand, ↓reduceIte]
        exact log_le_logUpper1000 hp.2.two_le (by omega)
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          ((if isPrimeCandidate k then logUpper1000 k else 0 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
          omega
        · intro k _ _
          positivity

end ThetaBound10k

theorem leaf_theta_nat_lt_F6575 (n : ℕ) (h1 : (1000 : ℝ) ≤ (n : ℝ)) (h2 : (n : ℝ) ≤ 10 ^ 4) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  have hn1 : 1000 ≤ n := by exact_mod_cast h1
  have hn2 : n ≤ 10000 := by
    have : (n : ℝ) ≤ (10000 : ℕ) := by norm_num at h2 ⊢; exact h2
    exact_mod_cast this
  have hth := ThetaBound10k.theta_le_accBefore hn2
  have hlt : ((ThetaBound10k.accBefore (n + 1) : ℕ) : ℝ) < ((1000 * n : ℕ) : ℝ) := by
    exact_mod_cast ThetaBound10k.accBefore_lt_1000n hn1 hn2
  push_cast at hlt
  linarith

end LL_DecompF6575

theorem solution :
    ∀ (n : ℕ), (1000 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ 10 ^ 4 →
      Chebyshev.theta (n : ℝ) < (n : ℝ) :=
  LL_DecompF6575.leaf_theta_nat_lt_F6575
