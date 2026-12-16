-- Prove2me | solution 1 for Gambini2026.hq_false
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:45:53.901915+00:00
-- url     : https://prove2.me/submissions/cf0a313b-639a-4e30-b2be-17b7e1b50ebc

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
def eS : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | j + 1, r + 1 => eS j (r + 1) + j * eS j r

theorem eS_eq_zero_of_lt : ∀ {j r : ℕ}, j < r → eS j r = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, r + 1, h => by
    simp only [eS, eS_eq_zero_of_lt (by omega : j < r + 1), eS_eq_zero_of_lt (by omega : j < r),
      mul_zero, add_zero]

theorem eS_zero_right : ∀ j, eS j 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem stirlingFirst_eq_eS (j : ℕ) : ∀ r, r ≤ j → Nat.stirlingFirst j (j - r) = eS j r := by
  induction j with
  | zero =>
    intro r h
    obtain rfl : r = 0 := by omega
    rfl
  | succ j ih =>
    intro r h
    rcases r with _ | r
    · simp [eS, Nat.stirlingFirst_self]
    rw [eS]
    rcases Nat.lt_or_ge r j with hr | hr
    · obtain ⟨m, hm⟩ : ∃ m, j - r = m + 1 := ⟨j - r - 1, by omega⟩
      have h1 : j + 1 - (r + 1) = m + 1 := by omega
      rw [h1, Nat.stirlingFirst_succ_succ, ← hm, ih r (by omega)]
      have h2 : m = j - (r + 1) := by omega
      rw [h2, ih (r + 1) (by omega)]
      ring
    · obtain rfl : r = j := by omega
      rw [Nat.sub_self, eS_eq_zero_of_lt (by omega : r < r + 1), Nat.stirlingFirst_succ_zero]
      rcases r with _ | r
      · rfl
      · rw [← ih (r + 1) le_rfl, Nat.sub_self, Nat.stirlingFirst_succ_zero]
        simp

/-- One step of the recurrence `e_r ← e_r + j e_{r-1}` modulo `M`. -/
def eStep (M j : ℕ) (l : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + j * b) % M) l (0 :: l)

/-- The residues of `e_0, …, e_k` of `∏_{i<j} (1 + i t)` modulo `M`. -/
def eL (M k : ℕ) : ℕ → List ℕ
  | 0 => (1 % M) :: List.replicate k 0
  | j + 1 => eStep M j (eL M k j)

theorem eL_length (M k : ℕ) : ∀ j, (eL M k j).length = k + 1
  | 0 => by simp [eL]
  | j + 1 => by simp [eL, eStep, eL_length M k j]

theorem eL_get (M k : ℕ) : ∀ j r, r ≤ k → (eL M k j)[r]? = some (eS j r % M)
  | 0, r, hr => by
    rcases r with _ | r
    · simp [eL, eS]
    · simp [eL, eS, List.getElem?_replicate]
      omega
  | j + 1, r, hr => by
    have hl := eL_length M k j
    simp only [eL, eStep, List.getElem?_zipWith]
    rcases r with _ | r
    · rw [eL_get M k j 0 hr]
      simp [eS, eS_zero_right]
    · rw [eL_get M k j (r + 1) hr, List.getElem?_cons_succ, eL_get M k j r (by omega)]
      simp only [Option.some.injEq, eS]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      simp [Nat.add_mod, Nat.mul_mod]

theorem stirling_mod (M N k : ℕ) (hk : k ≤ N) :
    (eL M k N)[k]? = some (Nat.stirlingFirst N (N - k) % M) := by
  rw [eL_get M k N k le_rfl, stirlingFirst_eq_eS N k hk]

/-- Reading off an exact valuation from a residue modulo `p^(v+1)`. -/
theorem padicValNat_of_mod (p : ℕ) [Fact p.Prime] (x v c : ℕ)
    (hx : x % p ^ (v + 1) = c * p ^ v) (hc : ¬ p ∣ c) : padicValNat p x = v := by
  have hp := (Fact.out : p.Prime)
  have hdecomp : x = p ^ v * (p * (x / p ^ (v + 1)) + c) := by
    have := Nat.div_add_mod x (p ^ (v + 1))
    rw [hx, pow_succ] at this
    rw [pow_succ] at *
    nlinarith [this]
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero p)
  have hx0 : x ≠ 0 := by
    rw [hdecomp]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by positivity)
  apply le_antisymm
  · by_contra hlt
    have : p ^ (v + 1) ∣ x := (padicValNat_dvd_iff_le hx0).2 (by omega)
    rw [hdecomp, pow_succ] at this
    have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) this
    exact hc ((Nat.dvd_add_right (dvd_mul_right p _)).1 h2)
  · exact (padicValNat_dvd_iff_le hx0).1 ⟨_, hdecomp⟩

/-- Binomial coefficient through factorials (fast in the kernel). -/
def chooseF (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

theorem chooseF_eq {n k : ℕ} (h : k ≤ n) : chooseF n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

/-- `bAll n = [B'_0, …, B'_{n-1}]`, computed with the recurrence `bernoulli'_def`. -/
def bAll : ℕ → List ℚ
  | 0 => []
  | n + 1 =>
    bAll n ++ [1 - (List.zipWith (fun k b => (chooseF n k : ℚ) / ((n : ℚ) - k + 1) * b)
      (List.range n) (bAll n)).sum]

theorem sum_zipWith_range (f : ℕ → ℚ → ℚ) (l : List ℚ) :
    (List.zipWith f (List.range l.length) l).sum =
      ∑ k ∈ Finset.range l.length, f k (l.getD k 0) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ,
      List.zipWith_append (by simp), List.sum_append, ih, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [List.getD_append _ _ _ _ hk]
    · simp

theorem bAll_spec : ∀ n, (bAll n).length = n ∧ ∀ k < n, (bAll n).getD k 0 = bernoulli' k
  | 0 => by simp [bAll]
  | n + 1 => by
    obtain ⟨hlen, hget⟩ := bAll_spec n
    refine ⟨by simp [bAll, hlen], fun k hk => ?_⟩
    rcases Nat.lt_or_ge k n with hkn | hkn
    · simp only [bAll]
      rw [List.getD_append _ _ _ _ (by omega), hget k hkn]
    · obtain rfl : k = n := by omega
      simp only [bAll]
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [bernoulli'_def k]
      congr 1
      have := sum_zipWith_range (fun j b => (chooseF k j : ℚ) / ((k : ℚ) - j + 1) * b) (bAll k)
      rw [hlen] at this
      rw [this]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hget j hj, chooseF_eq hj.le]

theorem bernoulli'_eq_bAll (n : ℕ) : bernoulli' n = (bAll (n + 1)).getD n 0 :=
  ((bAll_spec (n + 1)).2 n (by omega)).symm

/-- Exact `p`-adic valuation of a rational from its numerator and denominator. -/
theorem stir_val (p : ℕ) [Fact p.Prime] (N k v c : ℕ) (hk : k ≤ N)
    (h : (eL (p ^ (v + 1)) k N)[k]? = some (c * p ^ v)) (hc : ¬ p ∣ c) :
    padicValNat p (Nat.stirlingFirst N (N - k)) = v := by
  rw [stirling_mod _ N k hk, Option.some.injEq] at h
  exact padicValNat_of_mod p _ v c h hc

theorem bernoulli_eq_bAll {n : ℕ} (hn : n ≠ 1) : bernoulli n = (bAll (n + 1)).getD n 0 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one hn, bernoulli'_eq_bAll]


theorem valRat_negDiv (p : ℕ) [Fact p.Prime] (N D : ℕ) (hN : N ≠ 0) (hD : D ≠ 0) :
    padicValRat p (-(N : ℚ) / D) = (padicValNat p N : ℤ) - padicValNat p D := by
  rw [neg_div, padicValRat.neg, padicValRat.div (by exact_mod_cast hN) (by exact_mod_cast hD),
    padicValRat.of_nat, padicValRat.of_nat]

theorem bernoulli_32 : bernoulli 32 = -(7709321041217 : ℕ) / (510 : ℕ) := by
  rw [bernoulli_eq_bAll (by norm_num)]
  decide +kernel

theorem vB32 : padicValRat 37 (bernoulli 32) = 1 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [bernoulli_32, valRat_negDiv 37 _ _ (by norm_num) (by norm_num),
    padicValNat_of_mod 37 7709321041217 1 34 (by decide) (by decide),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 37 ∣ 510)]
  norm_num

theorem vS851 : padicValNat 37 (Nat.stirlingFirst 851 819) = 3 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  set_option maxRecDepth 100000 in
  exact stir_val 37 851 32 3 22 (by norm_num) (by decide +kernel) (by decide)

theorem prop_small :
    padicValNat 37 (Nat.stirlingFirst 851 819) = 3 ∧ padicValRat 37 (bernoulli 32) = 1 ∧
      HQAdmissible 37 23 1 32 ∧ ¬ HQPredicts 37 23 1 32 := by
  refine ⟨vS851, vB32, by unfold HQAdmissible; norm_num, ?_⟩
  unfold HQPredicts res
  rw [show 23 * 37 ^ 1 = 851 by norm_num, show (851 - 32 : ℕ) = 819 by norm_num, vS851,
    show 32 % (37 - 1) = 32 by norm_num, vB32]
  norm_num

theorem hq_false_arch :
    ¬ ∀ p a n k : ℕ, p.Prime → p ≠ 2 → Even k → res p k ≠ 0 → HQAdmissible p a n k →
      HQPredicts p a n k := fun H =>
  prop_small.2.2.2 (H 37 23 1 32 (by norm_num) (by norm_num) (by decide) (by decide)
    prop_small.2.2.1)

end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution :
    ¬ ∀ p a n k : ℕ, p.Prime → p ≠ 2 → Even k → res p k ≠ 0 → HQAdmissible p a n k →
      HQPredicts p a n k := by
  apply Gambini2026.hq_false_arch <;> assumption
