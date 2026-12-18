-- Prove2me | solution 1 for ChoresWMMS.claim_2_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:04:30.692263+00:00
-- url     : https://prove2.me/submissions/400d4099-64a9-4f61-a528-ddd876be6d29

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChoresWMMS
namespace C2I

/-- If `y ≤ x` are both of the form `ω / 2^p`, then `x = 2^d * y` for some `d`. -/
lemma dyadic_ratio (ω x y : ℝ) (hω : 0 < ω) (p q : ℕ) (hx : x = ω / 2 ^ p) (hy : y = ω / 2 ^ q)
    (hyx : y ≤ x) : ∃ d : ℕ, x = 2 ^ d * y := by
  have hpq : p ≤ q := by
    by_contra h
    rw [not_le] at h
    have h2 : (2:ℝ) ^ q < 2 ^ p := pow_lt_pow_right₀ (by norm_num) h
    have : ω / 2 ^ p < ω / 2 ^ q := div_lt_div_of_pos_left hω (by positivity) h2
    rw [← hx, ← hy] at this; linarith
  refine ⟨q - p, ?_⟩
  rw [hx, hy]
  have : (2:ℝ) ^ q = 2 ^ p * 2 ^ (q - p) := by rw [← pow_add, Nat.add_sub_cancel' hpq]
  rw [this]; field_simp

end C2I
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C2I Finset in
theorem solution (ω : ℝ) (hω : 0 < ω) (r : ℕ) (o : ℕ → ℝ) (t : ℕ)
    (hdy : ∀ s < t, ∃ p : ℕ, o s = ω / 2 ^ p)
    (hle : ∀ s < t, o s ≤ ω / 2 ^ r)
    (hmono : ∀ s, s + 1 < t → o (s + 1) ≤ o s)
    (hpre : ∀ h < t, ∑ s ∈ range h, o s < 3 * (ω / 2 ^ r)) :
    ∀ h < t, (∃ q : ℕ, 3 * (ω / 2 ^ r) - ∑ s ∈ range (h + 1), o s = q * o h) ∧
      ∑ s ∈ range (h + 1), o s ≤ 3 * (ω / 2 ^ r) := by
  have hpos : ∀ s < t, 0 < o s := fun s hs => by
    obtain ⟨p, hp⟩ := hdy s hs; rw [hp]; positivity
  have key : ∀ h < t, ∃ q : ℕ, 3 * (ω / 2 ^ r) - ∑ s ∈ range (h + 1), o s = q * o h := by
    intro h
    induction h with
    | zero =>
      intro ht
      obtain ⟨p, hp⟩ := hdy 0 ht
      obtain ⟨d, hd⟩ := dyadic_ratio ω (ω / 2 ^ r) (o 0) hω r p rfl hp (hle 0 ht)
      refine ⟨3 * 2 ^ d - 1, ?_⟩
      have h1 : 1 ≤ 3 * 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
      rw [Finset.sum_range_one, hd]
      push_cast [Nat.cast_sub h1]
      ring
    | succ h ih =>
      intro ht
      obtain ⟨q, hq⟩ := ih (by omega)
      obtain ⟨p1, hp1⟩ := hdy h (by omega)
      obtain ⟨p2, hp2⟩ := hdy (h + 1) ht
      obtain ⟨d, hd⟩ := dyadic_ratio ω (o h) (o (h + 1)) hω p1 p2 hp1 hp2 (hmono h ht)
      have hlt := hpre (h + 1) ht
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0
          have := hpos h (by omega)
          simp at hq; linarith
        · exact h0
      refine ⟨q * 2 ^ d - 1, ?_⟩
      have h1 : 1 ≤ q * 2 ^ d := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by positivity))
      rw [Finset.sum_range_succ, ← sub_sub, hq, hd]
      push_cast [Nat.cast_sub h1]
      ring
  intro h ht
  refine ⟨key h ht, ?_⟩
  obtain ⟨q, hq⟩ := key h ht
  have : 0 ≤ (q:ℝ) * o h := mul_nonneg (Nat.cast_nonneg _) (hpos h ht).le
  linarith
