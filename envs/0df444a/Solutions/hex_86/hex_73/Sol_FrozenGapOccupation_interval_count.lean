-- Prove2me | solution 1 for FrozenGapOccupation.interval_count
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:34:34.922804+00:00
-- url     : https://prove2.me/submissions/612405a8-8d47-42af-a925-62c2b1af64fb

import Mathlib

/-!
# Interval occupation of a forward-closed frozen-gap site set

The two frozen-gap letters act on integers by
`x ↦ (2187 x + c₁) / 2048` and `x ↦ (59049 x + c₂) / 65536`; the Collatz offsets are
`c₁ = 189`, `c₂ = 5103`.  Let `s` be a finite set of integers, all `≡ 9 (mod 10)` (odd and in the
native mod-5 section), such that every element has an integral successor in `s` under one of
the two letters.  Then every half-open interval `[Y, Y + W)` with `W ≥ 1` contains fewer than
`2 W^(3/40)` elements of `s`, stated in the integer form `N ^ 40 < 2 ^ 40 * W ^ 3`.

Proof.  If two elements share their next step under the same letter, of denominator `2^K`,
and their successors are congruent modulo `10 * 2^j`, then the elements themselves are
congruent modulo `10 * 2^(j+K)` (the slopes are prime to `10`).  So a subset of `s` that is
pairwise incongruent modulo `10 * 2^k` splits by first letter into two sets which map
injectively onto subsets pairwise incongruent modulo `10 * 2^(k-11)` and `10 * 2^(k-16)`.
With `r = 13167/12500 < 2^(3/40)` and `r^5 + 1 ≤ r^16`, induction bounds such a subset by
`r^(k+15)`; an interval of width `W < 10 * 2^k` with `5 * 2^k ≤ W` gives the claim.  This is
the weighted prefix-free (Kraft) argument with the stopping-word tree unrolled into the
induction.
-/

namespace FrozenGapOccupation

lemma ratio_rec : (13167 / 12500 : ℚ) ^ 5 + 1 ≤ (13167 / 12500 : ℚ) ^ 16 := by norm_num

lemma ratio_pow40 : (13167 / 12500 : ℚ) ^ 40 ≤ 8 := by norm_num

lemma one_le_ratio_pow (n : ℕ) : (1 : ℚ) ≤ (13167 / 12500 : ℚ) ^ n :=
  one_le_pow₀ (by norm_num)

lemma cop10a : IsCoprime (10 : ℤ) 2187 := ⟨-656, 3, by norm_num⟩
lemma cop2a : IsCoprime (2 : ℤ) 2187 := ⟨-1093, 1, by norm_num⟩
lemma cop10b : IsCoprime (10 : ℤ) 59049 := ⟨-53144, 9, by norm_num⟩
lemma cop2b : IsCoprime (2 : ℤ) 59049 := ⟨-29524, 1, by norm_num⟩

/-- Distinct elements all `≡ 9 (mod 10)` and pairwise incongruent mod `10`: at most one. -/
lemma card_le_one_of_mod_ten (T : Finset ℤ) (hmod : ∀ x ∈ T, x % 10 = 9) (j : ℕ) (hj : j = 0)
    (hinc : ∀ x ∈ T, ∀ y ∈ T, (10 * 2 ^ j : ℤ) ∣ x - y → x = y) : T.card ≤ 1 := by
  subst hj
  rw [Finset.card_le_one]
  intro x hx y hy
  apply hinc x hx y hy
  have h1 := hmod x hx
  have h2 := hmod y hy
  rw [pow_zero, mul_one]
  omega

/-- Exact 2-adic spacing: a common letter lifts a congruence modulo `10 * 2^j` on the
successors to a congruence modulo `10 * 2^k`, `k ≤ j + K`, on the sources. -/
lemma spacing (a c D : ℤ) (K j k : ℕ) (hD : D = 2 ^ K) (h10 : IsCoprime (10 : ℤ) a)
    (h2 : IsCoprime (2 : ℤ) a) (hk : k ≤ j + K) (x y : ℤ) (hx : D ∣ a * x + c)
    (hy : D ∣ a * y + c) (h : (10 * 2 ^ j : ℤ) ∣ (a * x + c) / D - (a * y + c) / D) :
    (10 * 2 ^ k : ℤ) ∣ x - y := by
  have ex : (a * x + c) / D * D = a * x + c := Int.ediv_mul_cancel hx
  have ey : (a * y + c) / D * D = a * y + c := Int.ediv_mul_cancel hy
  have hcop : IsCoprime (10 * 2 ^ k : ℤ) a := h10.mul_left h2.pow_left
  apply hcop.dvd_of_dvd_mul_left
  obtain ⟨m, hm⟩ := h
  have hpow : (2 : ℤ) ^ k ∣ 2 ^ j * 2 ^ K := by
    rw [← pow_add]
    exact pow_dvd_pow 2 hk
  obtain ⟨e, he⟩ := hpow
  refine ⟨m * e, ?_⟩
  have hax : a * (x - y) = ((a * x + c) / D - (a * y + c) / D) * D := by
    rw [sub_mul, ex, ey]
    ring
  rw [hax, hm, hD]
  linear_combination (10 * m) * he

/-- One letter maps a pairwise-incongruent subset injectively onto a pairwise-incongruent
subset of `s`, with the modulus exponent lowered by the letter's binary clock. -/
lemma image_step (s : Finset ℤ) (a c D : ℤ) (K k : ℕ) (hD : D = 2 ^ K)
    (h10 : IsCoprime (10 : ℤ) a) (h2 : IsCoprime (2 : ℤ) a) (T : Finset ℤ)
    (hT : ∀ x ∈ T, D ∣ a * x + c ∧ (a * x + c) / D ∈ s)
    (hinc : ∀ x ∈ T, ∀ y ∈ T, (10 * 2 ^ k : ℤ) ∣ x - y → x = y) :
    T.image (fun x => (a * x + c) / D) ⊆ s ∧
    (T.image (fun x => (a * x + c) / D)).card = T.card ∧
    ∀ u ∈ T.image (fun x => (a * x + c) / D), ∀ v ∈ T.image (fun x => (a * x + c) / D),
      (10 * 2 ^ (k - K) : ℤ) ∣ u - v → u = v := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact (hT x hx).2
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxy' : (a * x + c) / D = (a * y + c) / D := hxy
    apply hinc x hx y hy
    apply spacing a c D K (k - K) k hD h10 h2 (by omega) x y (hT x hx).1 (hT y hy).1
    rw [hxy', sub_self]
    exact dvd_zero _
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [hinc x hx y hy
      (spacing a c D K (k - K) k hD h10 h2 (by omega) x y (hT x hx).1 (hT y hy).1 huv)]

/-- The counting recursion: a subset of `s` pairwise incongruent modulo `10 * 2^k` has at most
`r^(k+15)` elements, `r = 13167/12500`. -/
theorem card_bound (c₁ c₂ : ℤ) (s : Finset ℤ) (hmod : ∀ x ∈ s, x % 10 = 9)
    (hstep : ∀ x ∈ s, (2048 ∣ 2187 * x + c₁ ∧ (2187 * x + c₁) / 2048 ∈ s) ∨
      (65536 ∣ 59049 * x + c₂ ∧ (59049 * x + c₂) / 65536 ∈ s)) (k : ℕ) :
    ∀ T : Finset ℤ, T ⊆ s → (∀ x ∈ T, ∀ y ∈ T, (10 * 2 ^ k : ℤ) ∣ x - y → x = y) →
      (T.card : ℚ) ≤ (13167 / 12500 : ℚ) ^ (k + 15) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T hTs hinc
  have hsub : ∀ (K : ℕ) (U : Finset ℤ), U ⊆ s → 0 < K →
      (∀ u ∈ U, ∀ v ∈ U, (10 * 2 ^ (k - K) : ℤ) ∣ u - v → u = v) →
      (U.card : ℚ) ≤ (13167 / 12500 : ℚ) ^ (k + 15 - K) := by
    intro K U hUs hK hU
    rcases Nat.eq_zero_or_pos (k - K) with h0 | hpos
    · have h1 : U.card ≤ 1 :=
        card_le_one_of_mod_ten U (fun x hx => hmod x (hUs hx)) (k - K) h0 hU
      calc (U.card : ℚ) ≤ 1 := by exact_mod_cast h1
        _ ≤ _ := one_le_ratio_pow _
    · have hb := ih (k - K) (by omega) U hUs hU
      have e : k - K + 15 = k + 15 - K := by omega
      rw [e] at hb
      exact hb
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have h1 : T.card ≤ 1 := card_le_one_of_mod_ten T (fun x hx => hmod x (hTs hx)) 0 rfl hinc
    calc (T.card : ℚ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := one_le_ratio_pow _
  · set T1 := T.filter (fun x => 2048 ∣ 2187 * x + c₁ ∧ (2187 * x + c₁) / 2048 ∈ s)
    set T2 := T.filter (fun x => ¬ (2048 ∣ 2187 * x + c₁ ∧ (2187 * x + c₁) / 2048 ∈ s))
    have hcard : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
    have hinc1 : ∀ x ∈ T1, ∀ y ∈ T1, (10 * 2 ^ k : ℤ) ∣ x - y → x = y := fun x hx y hy =>
      hinc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hinc2 : ∀ x ∈ T2, ∀ y ∈ T2, (10 * 2 ^ k : ℤ) ∣ x - y → x = y := fun x hx y hy =>
      hinc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    obtain ⟨hs1, hc1, hi1⟩ := image_step s 2187 c₁ 2048 11 k (by norm_num) cop10a cop2a T1
      (fun x hx => (Finset.mem_filter.mp hx).2) hinc1
    obtain ⟨hs2, hc2, hi2⟩ := image_step s 59049 c₂ 65536 16 k (by norm_num) cop10b cop2b T2
      (fun x hx => (hstep x (hTs (Finset.mem_filter.mp hx).1)).resolve_left
        (Finset.mem_filter.mp hx).2) hinc2
    have b1 := hsub 11 _ hs1 (by norm_num) hi1
    have b2 := hsub 16 _ hs2 (by norm_num) hi2
    rw [hc1] at b1
    rw [hc2] at b2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e1 : m + 1 + 15 - 11 = m + 5 := by omega
    have e2 : m + 1 + 15 - 16 = m := by omega
    rw [e1] at b1
    rw [e2] at b2
    have hr : (0 : ℚ) ≤ (13167 / 12500 : ℚ) ^ m := by positivity
    calc (T.card : ℚ) = (T1.card : ℚ) + T2.card := by exact_mod_cast hcard.symm
      _ ≤ (13167 / 12500 : ℚ) ^ (m + 5) + (13167 / 12500 : ℚ) ^ m := add_le_add b1 b2
      _ = (13167 / 12500 : ℚ) ^ m * ((13167 / 12500 : ℚ) ^ 5 + 1) := by ring
      _ ≤ (13167 / 12500 : ℚ) ^ m * (13167 / 12500 : ℚ) ^ 16 :=
          mul_le_mul_of_nonneg_left ratio_rec hr
      _ = (13167 / 12500 : ℚ) ^ (m + 1 + 15) := by ring

/-- **Interval occupation**, general offsets.  A finite set of integers `≡ 9 (mod 10)`, each of
which has an integral successor in the set under `x ↦ (2187 x + c₁)/2048` or
`x ↦ (59049 x + c₂)/65536`, has fewer than `2 W^(3/40)` elements in any `[Y, Y + W)`,
`W ≥ 1`. -/
theorem interval_count (c₁ c₂ : ℤ) (s : Finset ℤ) (hmod : ∀ x ∈ s, x % 10 = 9)
    (hstep : ∀ x ∈ s, (2048 ∣ 2187 * x + c₁ ∧ (2187 * x + c₁) / 2048 ∈ s) ∨
      (65536 ∣ 59049 * x + c₂ ∧ (59049 * x + c₂) / 65536 ∈ s))
    (Y : ℤ) (W : ℕ) (hW : 1 ≤ W) :
    (s.filter (fun x => Y ≤ x ∧ x < Y + W)).card ^ 40 < 2 ^ 40 * W ^ 3 := by
  set T := s.filter (fun x => Y ≤ x ∧ x < Y + W)
  have hTs : T ⊆ s := Finset.filter_subset _ _
  have hclose : ∀ x ∈ T, ∀ y ∈ T, |x - y| < (W : ℤ) := by
    intro x hx y hy
    obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hy1, hy2⟩ := Finset.mem_filter.mp hy
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  rcases Nat.lt_or_ge W 5 with hW5 | hW5
  · have hW' : (W : ℤ) < 5 := by exact_mod_cast hW5
    have h1 : T.card ≤ 1 := by
      apply card_le_one_of_mod_ten T (fun x hx => hmod x (hTs hx)) 0 rfl
      intro x hx y hy hd
      have hlt : |x - y| < 10 * 2 ^ 0 := by
        have := hclose x hx y hy
        rw [pow_zero, mul_one]
        linarith
      have := Int.eq_zero_of_abs_lt_dvd hd hlt
      linarith
    have hW3 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ hW
    calc T.card ^ 40 ≤ 1 ^ 40 := Nat.pow_le_pow_left h1 40
      _ < 2 ^ 40 * W ^ 3 := by rw [one_pow]; omega
  · have hpos : W / 5 ≠ 0 := by omega
    have hlo : 2 ^ Nat.log 2 (W / 5) ≤ W / 5 := Nat.pow_log_le_self 2 hpos
    have hhi : W / 5 < 2 ^ (Nat.log 2 (W / 5) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    set k := Nat.log 2 (W / 5)
    rw [pow_succ] at hhi
    have hlo' : 5 * 2 ^ k ≤ W := by omega
    have hhi' : W < 10 * 2 ^ k := by omega
    have hinc : ∀ x ∈ T, ∀ y ∈ T, (10 * 2 ^ k : ℤ) ∣ x - y → x = y := by
      intro x hx y hy hd
      have hlt : |x - y| < 10 * 2 ^ k := by
        have h1 := hclose x hx y hy
        have h2 : (W : ℤ) < 10 * 2 ^ k := by exact_mod_cast hhi'
        linarith
      have := Int.eq_zero_of_abs_lt_dvd hd hlt
      linarith
    have hb := card_bound c₁ c₂ s hmod hstep k T hTs hinc
    have h40 : (T.card : ℚ) ^ 40 ≤ 8 ^ (k + 15) := by
      calc (T.card : ℚ) ^ 40 ≤ ((13167 / 12500 : ℚ) ^ (k + 15)) ^ 40 :=
            pow_le_pow_left₀ (by positivity) hb 40
        _ = ((13167 / 12500 : ℚ) ^ 40) ^ (k + 15) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ 8 ^ (k + 15) := pow_le_pow_left₀ (by norm_num) ratio_pow40 _
    have h40' : T.card ^ 40 ≤ 8 ^ (k + 15) := by exact_mod_cast h40
    have h8 : (8 : ℕ) ^ k = (2 ^ k) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3 : 125 * 8 ^ k ≤ W ^ 3 := by
      calc 125 * 8 ^ k = (5 * 2 ^ k) ^ 3 := by rw [h8]; ring
        _ ≤ W ^ 3 := Nat.pow_le_pow_left hlo' 3
    have hp : 0 < 8 ^ k := by positivity
    calc T.card ^ 40 ≤ 8 ^ (k + 15) := h40'
      _ = 8 ^ 15 * 8 ^ k := by rw [pow_add, mul_comm]
      _ < 2 ^ 40 * W ^ 3 := by
        generalize 8 ^ k = a at hp h3 ⊢
        generalize W ^ 3 = b at h3 ⊢
        norm_num
        omega

/-- The Collatz frozen-gap offsets `189`, `5103`. -/
theorem interval_count_collatz (s : Finset ℤ) (hmod : ∀ x ∈ s, x % 10 = 9)
    (hstep : ∀ x ∈ s, (2048 ∣ 2187 * x + 189 ∧ (2187 * x + 189) / 2048 ∈ s) ∨
      (65536 ∣ 59049 * x + 5103 ∧ (59049 * x + 5103) / 65536 ∈ s))
    (Y : ℤ) (W : ℕ) (hW : 1 ≤ W) :
    (s.filter (fun x => Y ≤ x ∧ x < Y + W)).card ^ 40 < 2 ^ 40 * W ^ 3 :=
  interval_count 189 5103 s hmod hstep Y W hW

/-- Non-vacuity: the two-site cycle `9 → 19 → 9` with offsets `c₁ = 19229`, `c₂ = -532107`
satisfies every hypothesis, and both sites lie in `[9, 20)`. -/
example :
    (∀ x ∈ ({9, 19} : Finset ℤ), x % 10 = 9) ∧
    (∀ x ∈ ({9, 19} : Finset ℤ),
      (2048 ∣ 2187 * x + 19229 ∧ (2187 * x + 19229) / 2048 ∈ ({9, 19} : Finset ℤ)) ∨
      (65536 ∣ 59049 * x + (-532107) ∧
        (59049 * x + (-532107)) / 65536 ∈ ({9, 19} : Finset ℤ))) ∧
    (({9, 19} : Finset ℤ).filter (fun x => (9 : ℤ) ≤ x ∧ x < 9 + (11 : ℕ))).card = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · rw [Finset.mem_singleton.mp hx]
      norm_num
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · left
      norm_num
    · rw [Finset.mem_singleton.mp hx]
      right
      norm_num
  · rfl

end FrozenGapOccupation

theorem solution (c₁ c₂ : ℤ) (s : Finset ℤ) (hmod : ∀ x ∈ s, x % 10 = 9)
    (hstep : ∀ x ∈ s, (2048 ∣ 2187 * x + c₁ ∧ (2187 * x + c₁) / 2048 ∈ s) ∨
      (65536 ∣ 59049 * x + c₂ ∧ (59049 * x + c₂) / 65536 ∈ s))
    (Y : ℤ) (W : ℕ) (hW : 1 ≤ W) :
    (s.filter (fun x => Y ≤ x ∧ x < Y + W)).card ^ 40 < 2 ^ 40 * W ^ 3 :=
  FrozenGapOccupation.interval_count c₁ c₂ s hmod hstep Y W hW
