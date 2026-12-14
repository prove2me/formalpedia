-- Prove2me | solution 1 for WernerNondistill.eq_87
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:57:05.08818+00:00
-- url     : https://prove2.me/submissions/eb33d865-d646-4a8d-9dd7-0e9eca16427a

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

open Matrix

open WernerNondistill

namespace P2M_a975c2fc

lemma diff_pow (n : ℕ) (a : ℝ) : (1 + a) ^ n - (1 - a) ^ n =
    ∑ j ∈ Finset.range (n + 1), (a ^ j - (-a) ^ j) * (n.choose j : ℝ) := by
  have h1 := add_pow a 1 n
  have h2 := add_pow (-a) 1 n
  rw [add_comm 1 a, sub_eq_add_neg 1 a, add_comm 1 (-a), h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [one_pow, mul_one]; ring

lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ l ∈ Finset.range n, (f (2 * l) + f (2 * l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma sum_range_split (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = ∑ j ∈ Finset.range m, (f j + f (2 * m - j)) + f m := by
  rw [show 2 * m + 1 = (m + 1) + m by ring, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_add_distrib]
  have : ∑ x ∈ Finset.range m, f (m + 1 + x) = ∑ j ∈ Finset.range m, f (2 * m - j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    congr 1; omega
  rw [this]; ring

/-- odd case -/
lemma odd_diff (m : ℕ) (a : ℝ) : (1 + a) ^ (2 * m + 1) - (1 - a) ^ (2 * m + 1) =
    2 * ∑ l ∈ Finset.range m, ((2 * m + 1).choose (2 * l + 1) : ℝ) * a ^ (2 * l + 1)
      + 2 * a ^ (2 * m + 1) := by
  rw [diff_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul,
    Finset.sum_range_succ, Finset.mul_sum]
  have h0 : ∀ l : ℕ, (-a) ^ (2 * l) = a ^ (2 * l) := fun l => by rw [pow_mul, pow_mul, neg_sq]
  have h1 : ∀ l : ℕ, (-a) ^ (2 * l + 1) = - a ^ (2 * l + 1) := fun l => by
    rw [pow_succ, pow_succ, h0]; ring
  simp only [h0, h1, sub_self, zero_mul, zero_add, Nat.choose_self, Nat.cast_one]
  rw [Finset.sum_congr rfl (fun l _ => by ring :
    ∀ l ∈ Finset.range m, (a ^ (2 * l + 1) - -a ^ (2 * l + 1)) * ((2 * m + 1).choose (2 * l + 1) : ℝ)
      = 2 * (((2 * m + 1).choose (2 * l + 1) : ℝ) * a ^ (2 * l + 1)))]
  ring

/-- even case -/
lemma even_diff (m : ℕ) (a : ℝ) : (1 + a) ^ (2 * m) - (1 - a) ^ (2 * m) =
    2 * ∑ j ∈ (Finset.Ico 1 m).filter Odd, ((2 * m).choose j : ℝ) * (a ^ j + a ^ (2 * m - j))
      + (if Odd m then 2 * ((2 * m).choose m : ℝ) * a ^ m else 0) := by
  rw [diff_pow, sum_range_split]
  have hpar : ∀ j : ℕ, (-a) ^ j = if Odd j then - a ^ j else a ^ j := by
    intro j
    split_ifs with h
    · exact h.neg_pow a
    · exact (Nat.not_odd_iff_even.mp h).neg_pow a
  congr 1
  · rw [Finset.mul_sum, Finset.sum_filter]
    have hfil : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range m, (if Odd j then g j else 0) =
        ∑ j ∈ Finset.Ico 1 m, (if Odd j then g j else 0) := by
      intro g
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
        simp
    rw [← hfil]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hjle : j ≤ 2 * m := by omega
    rw [Nat.choose_symm hjle, hpar j, hpar (2 * m - j)]
    by_cases hj' : Odd j
    · have : Odd (2 * m - j) := by
        obtain ⟨t, ht⟩ := hj'
        exact ⟨m - t - 1, by omega⟩
      simp only [hj', this, if_true]; ring
    · have : ¬ Odd (2 * m - j) := by
        intro h
        apply hj'
        obtain ⟨t, ht⟩ := h
        exact ⟨m - t - 1, by omega⟩
      simp only [hj', this, if_false]; ring
  · rw [hpar m]
    split_ifs <;> ring

lemma identity (k : ℕ) (a : ℝ) : pPoly k a - rPoly k a =
      if Odd k then 2 * a ^ k
      else 2 * a ^ k + ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j)
        + (if Odd (k / 2) then 1 / 2 * (k.choose (k / 2) : ℝ) * a ^ (k / 2) else 0) := by
  rcases Nat.even_or_odd k with hke | hko
  · have hk2 : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by obtain ⟨t, ht⟩ := hke; omega⟩
    have hdiv : 2 * m / 2 = m := by omega
    simp only [pPoly, rPoly, hk2, if_false, hdiv]
    have h := even_diff m a
    set S := (Finset.Ico 1 m).filter Odd
    have e1 : ∑ j ∈ S, ((2 * m).choose j : ℝ) * (2 * a ^ j + a ^ (2 * m - j)) =
        2 * ∑ j ∈ S, ((2 * m).choose j : ℝ) * a ^ j +
          ∑ j ∈ S, ((2 * m).choose j : ℝ) * a ^ (2 * m - j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have e2 : ∑ j ∈ S, ((2 * m).choose j : ℝ) * (a ^ j + a ^ (2 * m - j)) =
        ∑ j ∈ S, ((2 * m).choose j : ℝ) * a ^ j +
          ∑ j ∈ S, ((2 * m).choose j : ℝ) * a ^ (2 * m - j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e1]; rw [e2] at h
    split_ifs at h ⊢ <;> linarith
  · have hk2 : Odd k := hko
    obtain ⟨m, rfl⟩ := hko
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [pPoly, rPoly, hk2, if_true, hdiv]
    have := odd_diff m a
    linarith

lemma rhs_pos (k : ℕ) (a : ℝ) (ha : 0 < a) : 0 <
      (if Odd k then 2 * a ^ k
      else 2 * a ^ k + ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j)
        + (if Odd (k / 2) then 1 / 2 * (k.choose (k / 2) : ℝ) * a ^ (k / 2) else 0)) := by
  have h1 : 0 < 2 * a ^ k := by positivity
  have h2 : 0 ≤ ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have h3 : 0 ≤ (if Odd (k / 2) then 1 / 2 * (k.choose (k / 2) : ℝ) * a ^ (k / 2) else 0) := by
    split_ifs <;> positivity
  split_ifs at h3 ⊢ <;> linarith

lemma pPoly_cont (k : ℕ) : Continuous (pPoly k) := by
  unfold pPoly
  by_cases h : Odd k
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]
    by_cases h' : Odd (k / 2)
    · simp only [h', if_true]; fun_prop
    · simp only [h', if_false]; fun_prop

lemma rPoly_cont (k : ℕ) : Continuous (rPoly k) := by
  unfold rPoly; fun_prop

lemma pPoly_half (k : ℕ) (hk : 2 ≤ k) : pPoly k (1 / 2) ≤ 0 := by
  rcases Nat.even_or_odd k with hke | hko
  · have hk2 : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by obtain ⟨t, ht⟩ := hke; omega⟩
    have hdiv : 2 * m / 2 = m := by omega
    simp only [pPoly, hk2, if_false, hdiv]
    rcases (show m = 1 ∨ 2 ≤ m by omega) with hm | hm
    · subst hm; norm_num
    · have hmem : 1 ∈ (Finset.Ico 1 m).filter Odd := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨le_refl _, by omega⟩, odd_one⟩
      have hS := Finset.single_le_sum (f := fun j => ((2 * m).choose j : ℝ) *
        (2 * (1 / 2 : ℝ) ^ j + (1 / 2) ^ (2 * m - j))) (fun j _ => by positivity) hmem
      simp only [Nat.choose_one_right, pow_one] at hS
      have h3 : 0 ≤ (if Odd m then (3 / 2 : ℝ) * ((2 * m).choose m : ℝ) * (1 / 2) ^ m else 0) := by
        split_ifs <;> positivity
      have h4 : (1 / 2 : ℝ) ^ (2 * m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h5 : (0 : ℝ) ≤ (1 / 2) ^ (2 * m - 1) := by positivity
      have h6 : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
      push_cast at hS h6
      nlinarith
  · have hk2 : Odd k := hko
    obtain ⟨m, rfl⟩ := hko
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [pPoly, hk2, if_true, hdiv]
    have hm : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hS := Finset.single_le_sum (f := fun l => ((2 * m + 1).choose (2 * l + 1) : ℝ) *
        (1 / 2 : ℝ) ^ (2 * l + 1)) (fun j _ => by positivity) hm
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_one] at hS
    have h6 : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
    push_cast at hS h6
    nlinarith

end P2M_a975c2fc

open P2M_a975c2fc in
theorem solution (k : ℕ) (hk : 2 ≤ k) :
    (∀ a : ℝ, pPoly k a - rPoly k a =
      if Odd k then 2 * a ^ k
      else 2 * a ^ k + ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j)
        + (if Odd (k / 2) then 1 / 2 * (k.choose (k / 2) : ℝ) * a ^ (k / 2) else 0)) ∧
    (∀ a : ℝ, 0 < a → rPoly k a < pPoly k a) ∧
    eta k < gamma k := by
  have hlt : ∀ a : ℝ, 0 < a → rPoly k a < pPoly k a := fun a ha => by
    have := identity k a
    have := rhs_pos k a ha
    linarith
  refine ⟨identity k, hlt, ?_⟩
  have hr_half : rPoly k (1 / 2) < 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have h1 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
    have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : rPoly (n + 2) (1 / 2) = 1 + (1 / 2) ^ n * (1 / 4) - (3 / 2) ^ n * (9 / 4) := by
      simp only [rPoly]; ring
    rw [this]; nlinarith
  have hr0 : rPoly k 0 = 1 := by simp [rPoly]
  obtain ⟨η, ⟨hη0, hη1⟩, hηr⟩ : ∃ η ∈ Set.Icc (0 : ℝ) (1 / 2), rPoly k η = 0 := by
    have := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 2 by norm_num) (rPoly_cont k).continuousOn
    exact this ⟨hr_half.le, by rw [hr0]; norm_num⟩
  have hηpos : 0 < η := by
    rcases eq_or_lt_of_le hη0 with h | h
    · subst h; rw [hr0] at hηr; norm_num at hηr
    · exact h
  have hanti : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → rPoly k y < rPoly k x := by
    intro x y hx hxy hy
    simp only [rPoly]
    have h1 : (1 - y) ^ k ≤ (1 - x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : (1 + x) ^ k < (1 + y) ^ k := pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    linarith
  have heta : eta k ≤ η := by
    unfold eta
    refine csSup_le ⟨η, ⟨hηpos, by linarith⟩, hηr⟩ ?_
    rintro a ⟨⟨ha0, ha1⟩, har⟩
    by_contra hlt'
    have := hanti η a hη0 (not_le.mp hlt') ha1
    linarith
  have hpη : 0 < pPoly k η := by have := hlt η hηpos; linarith
  obtain ⟨c, ⟨hc0, hc1⟩, hcp⟩ : ∃ c ∈ Set.Icc η (1 / 2), pPoly k c = 0 := by
    have := intermediate_value_Icc' hη1 (pPoly_cont k).continuousOn
    exact this ⟨pPoly_half k hk, hpη.le⟩
  have hcη : η < c := by
    rcases eq_or_lt_of_le hc0 with h | h
    · subst h; linarith
    · exact h
  have hgamma : c ≤ gamma k := by
    unfold gamma
    exact le_csSup ⟨1 / 2, fun a ha => ha.1.2⟩ ⟨⟨by linarith, hc1⟩, hcp⟩
  linarith
