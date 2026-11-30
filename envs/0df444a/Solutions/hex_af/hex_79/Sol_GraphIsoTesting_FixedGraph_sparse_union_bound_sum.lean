-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.sparse_union_bound_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:58:08.583525+00:00
-- url     : https://prove2.me/submissions/0259fc6f-ec04-480c-b669-fa8ef3d6d9c6

import Mathlib

namespace GraphIsoTesting.FixedGraph

lemma sparseSum_exp_le (n : ℕ) : Real.exp (n : ℝ) ≤ 3 ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n

lemma sparseSum_pow_fact (n : ℕ) : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ 3 ^ n :=
  (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n).trans (sparseSum_exp_le n)

lemma sparseSum_term1 (m s : ℕ) (hs : 1 ≤ s) (hm : 0 < m) :
    (m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
        (9 * ((3 * s / 2 : ℕ) : ℝ) / (m : ℝ)) ^ (3 * s) ≤
      (157464 : ℝ) ^ s * ((s : ℝ) / m) ^ (2 * s - 3 * s / 2) := by
  set t := 3 * s / 2 with ht
  set u := 2 * s - t with hu
  have htle : t ≤ 2 * s := by omega
  have hu2 : u ≤ 2 * s := by omega
  have ht1 : 1 ≤ t := by omega
  have h3 : 3 * s = t + (s + u) := by omega
  have h3' : 3 * s = s + t + u := by omega
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  have spos : (0 : ℝ) < s := by exact_mod_cast hs
  have tpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hc1 := Nat.choose_le_pow_div (α := ℝ) s m
  have hc2 := Nat.choose_le_pow_div (α := ℝ) t m
  have hF : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hG : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hts := sparseSum_pow_fact t
  have hss := sparseSum_pow_fact s
  have htw : (t : ℝ) ^ (s + u) ≤ (2 * s) ^ (s + u) :=
    pow_le_pow_left₀ tpos.le (by exact_mod_cast htle) _
  have h9 : (9 * (t : ℝ) / m) ^ (3 * s) =
      9 ^ (3 * s) * (t : ℝ) ^ t * (t : ℝ) ^ (s + u) / ((m : ℝ) ^ s * (m : ℝ) ^ t * (m : ℝ) ^ u) := by
    rw [div_pow, mul_pow, ← pow_add, ← pow_add, ← h3', mul_assoc, ← pow_add, ← h3]
  have hnn : (0 : ℝ) ≤ (9 * (t : ℝ) / m) ^ (3 * s) := by positivity
  calc (m.choose s : ℝ) * (m.choose t : ℝ) * (9 * (t : ℝ) / m) ^ (3 * s)
      ≤ ((m : ℝ) ^ s / s.factorial) * ((m : ℝ) ^ t / t.factorial) * (9 * (t : ℝ) / m) ^ (3 * s) := by
        gcongr
    _ = 9 ^ (3 * s) * ((t : ℝ) ^ t / t.factorial) * (t : ℝ) ^ (s + u) / s.factorial / (m : ℝ) ^ u := by
        rw [h9]; field_simp
    _ ≤ 9 ^ (3 * s) * (3 : ℝ) ^ t * (2 * (s : ℝ)) ^ (s + u) / s.factorial / (m : ℝ) ^ u := by
        gcongr
    _ = 9 ^ (3 * s) * (3 : ℝ) ^ t * 2 ^ (s + u) * ((s : ℝ) ^ s / s.factorial) * ((s : ℝ) / m) ^ u := by
        rw [mul_pow, pow_add, div_pow, pow_add (s : ℝ)]; field_simp
    _ ≤ 9 ^ (3 * s) * (3 : ℝ) ^ (2 * s) * 2 ^ (3 * s) * (3 : ℝ) ^ s * ((s : ℝ) / m) ^ u := by
        gcongr
        · norm_num
        · norm_num
        · omega
    _ = (157464 : ℝ) ^ s * ((s : ℝ) / m) ^ u := by
        rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num


lemma sparseSum_term2 (m s : ℕ) (δ : ℝ) (hδ : 0 < δ) (hD : (157464 : ℝ) ^ 2 * δ ≤ 1 / 4)
    (hs : 1 ≤ s) (hm : 0 < m) (hsm : (s : ℝ) ≤ δ * m) :
    (157464 : ℝ) ^ s * ((s : ℝ) / m) ^ (2 * s - 3 * s / 2) ≤
      4 * 157464 ^ 2 * ((s : ℝ) / m) * (1 / 2) ^ s := by
  set u := 2 * s - 3 * s / 2 with hu
  have hu1 : 1 ≤ u := by omega
  have hsu : s ≤ 2 * u := by omega
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  set x : ℝ := (s : ℝ) / m with hx
  have hx0 : 0 ≤ x := by positivity
  have hxδ : x ≤ δ := by rw [hx, div_le_iff₀ mpos]; exact hsm
  obtain ⟨w, hw⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
  rw [hw]
  rw [hw] at hsu
  have h1 : x ^ (w + 1) ≤ x * δ ^ w := by
    rw [pow_succ, mul_comm]; gcongr
  have h2 : (157464 : ℝ) ^ s ≤ (157464 : ℝ) ^ 2 * ((157464 : ℝ) ^ 2) ^ w := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ((157464 : ℝ) ^ 2 * δ) ^ w ≤ (1 / 4) ^ w := pow_le_pow_left₀ (by positivity) hD w
  have h4 : ((1 : ℝ) / 4) ^ w ≤ 4 * (1 / 2) ^ s := by
    have : ((1 : ℝ) / 2) ^ (2 * (w + 1)) ≤ (1 / 2) ^ s :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsu
    rw [pow_mul] at this
    norm_num at this ⊢
    rw [pow_succ] at this
    linarith
  calc (157464 : ℝ) ^ s * x ^ (w + 1)
      ≤ ((157464 : ℝ) ^ 2 * ((157464 : ℝ) ^ 2) ^ w) * (x * δ ^ w) := by gcongr
    _ = (157464 : ℝ) ^ 2 * x * ((157464 : ℝ) ^ 2 * δ) ^ w := by rw [mul_pow]; ring
    _ ≤ (157464 : ℝ) ^ 2 * x * (4 * (1 / 2) ^ s) := by gcongr; exact h3.trans h4
    _ = 4 * 157464 ^ 2 * x * (1 / 2) ^ s := by ring

lemma sparseSum_geom (n : ℕ) :
    ∑ s ∈ Finset.range n, (s : ℝ) * (1 / 2) ^ s = 2 - 2 * (n + 1) * (1 / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sparseSum_geom_le (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (s : ℝ) * (1 / 2) ^ s ≤ 2 := by
  calc ∑ s ∈ Finset.Icc 1 N, (s : ℝ) * (1 / 2) ^ s
      ≤ ∑ s ∈ Finset.range (N + 1), (s : ℝ) * (1 / 2) ^ s := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intros; positivity
    _ = 2 - 2 * ((N + 1 : ℕ) + 1) * (1 / 2) ^ (N + 1) := sparseSum_geom _
    _ ≤ 2 := by
        have : (0 : ℝ) ≤ 2 * ((N + 1 : ℕ) + 1) * (1 / 2) ^ (N + 1) := by positivity
        linarith

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph in
theorem solution :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∑ s ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊,
        ((m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
          (9 * ((3 * s / 2 : ℕ) : ℝ) / (m : ℝ)) ^ (3 * s)) < 1 := by
  refine ⟨1 / (4 * 157464 ^ 2), by positivity, by norm_num, 8 * 157464 ^ 2 + 1, ?_⟩
  intro m hm
  have hm0 : 0 < m := by omega
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmR : (8 * 157464 ^ 2 + 1 : ℝ) ≤ m := by exact_mod_cast hm
  calc ∑ s ∈ Finset.Icc 1 ⌊1 / (4 * 157464 ^ 2) * (m : ℝ)⌋₊,
        ((m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
          (9 * ((3 * s / 2 : ℕ) : ℝ) / (m : ℝ)) ^ (3 * s))
      ≤ ∑ s ∈ Finset.Icc 1 ⌊1 / (4 * 157464 ^ 2) * (m : ℝ)⌋₊,
          (4 * 157464 ^ 2 / (m : ℝ)) * ((s : ℝ) * (1 / 2) ^ s) := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [Finset.mem_Icc] at hs
        have hsm : (s : ℝ) ≤ 1 / (4 * 157464 ^ 2) * m := by
          have h1 : (s : ℝ) ≤ (⌊1 / (4 * 157464 ^ 2) * (m : ℝ)⌋₊ : ℝ) := by exact_mod_cast hs.2
          exact h1.trans (Nat.floor_le (by positivity))
        refine (sparseSum_term1 m s hs.1 hm0).trans ((sparseSum_term2 m s _ (by positivity)
          (by norm_num) hs.1 hm0 hsm).trans (le_of_eq ?_))
        field_simp
    _ = (4 * 157464 ^ 2 / (m : ℝ)) * ∑ s ∈ Finset.Icc 1 ⌊1 / (4 * 157464 ^ 2) * (m : ℝ)⌋₊,
          ((s : ℝ) * (1 / 2) ^ s) := by rw [Finset.mul_sum]
    _ ≤ (4 * 157464 ^ 2 / (m : ℝ)) * 2 := by gcongr; exact sparseSum_geom_le _
    _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one mpos]; linarith

