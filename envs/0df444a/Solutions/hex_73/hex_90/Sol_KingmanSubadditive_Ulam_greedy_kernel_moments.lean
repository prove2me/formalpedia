-- Prove2me | solution 1 for KingmanSubadditive.Ulam.greedy_kernel_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:20.359324+00:00
-- url     : https://prove2.me/submissions/22d44534-133f-4279-9430-0988eebb58a9

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

open KingmanSubadditive.Ulam Finset

namespace GKM

lemma reindex (B : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ d ∈ stepSet B, f d = ∑ n ∈ range B, ∑ j ∈ range n, f (j + 1, n - j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun d => (⟨d.1 + d.2 - 1, d.1 - 1⟩ : Σ _ : ℕ, ℕ))
    (fun x => (x.2 + 1, x.1 - x.2)) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [stepSet, mem_filter, mem_product, mem_Icc, coe_filter] at hd
    simp only [mem_sigma, mem_range, coe_sigma, Set.mem_sigma_iff, mem_coe]
    omega
  · intro x hx
    simp only [mem_sigma, mem_range, coe_sigma, Set.mem_sigma_iff, mem_coe] at hx
    simp only [stepSet, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_setOf_eq]
    omega
  · intro d hd
    simp only [stepSet, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_setOf_eq] at hd
    ext <;> simp <;> omega
  · intro x hx
    simp only [mem_sigma, mem_range, coe_sigma, Set.mem_sigma_iff, mem_coe] at hx
    obtain ⟨n, j⟩ := x
    simp only at hx ⊢
    have h1 : j + 1 + (n - j) - 1 = n := by omega
    have h2 : j + 1 - 1 = j := by omega
    rw [h1, h2]
  · intro d hd
    simp only [stepSet, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_setOf_eq] at hd
    congr 1
    ext <;> simp <;> omega

lemma scan_eq {n j : ℕ} (hj : j < n) : scanIndex (j + 1, n - j) = n * (n - 1) / 2 + j := by
  unfold scanIndex
  have h : j + 1 + (n - j) = n + 1 := by omega
  simp only [h]
  have h3 : n + 1 - 2 = n - 1 := by omega
  rw [h3]
  simp

lemma T_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rcases n with _ | m
  · simp
  · have : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 1) * (m + 1 - 1) + (m + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

lemma geom_p (p : ℝ) (n : ℕ) : (∑ j ∈ range n, (1 - p) ^ j) * p = 1 - (1 - p) ^ n := by
  have := geom_sum_mul (1 - p) n
  linarith [show (∑ j ∈ range n, (1 - p) ^ j) * (1 - p - 1) = -((∑ j ∈ range n, (1 - p) ^ j) * p)
    by ring]

/-- Bernoulli: 1 - q^k ≤ k p. -/
lemma bern (p : ℝ) (hp1 : p ≤ 1) (k : ℕ) : 1 - (1 - p) ^ k ≤ k * p := by
  have := one_add_mul_le_pow (a := -p) (by linarith) k
  have h : (1 + -p) = 1 - p := by ring
  rw [h] at this
  linarith

/-- termwise pairing inequality -/
lemma pair_term (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (n j : ℕ) (hj : j < n) :
    0 ≤ ((n : ℝ) - 2 * j - 1) * ((1 - p) ^ j - (1 - p) ^ (n - 1 - j)) ∧
    ((n : ℝ) - 2 * j - 1) * ((1 - p) ^ j - (1 - p) ^ (n - 1 - j)) ≤
      p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ j + (1 - p) ^ (n - 1 - j)) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  rcases le_or_gt (2 * j + 1) n with h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * j + 1 + k := ⟨n - (2 * j + 1), by omega⟩
    have he : n - 1 - j = j + k := by omega
    rw [he, pow_add]
    have hc : (n : ℝ) - 2 * j - 1 = k := by rw [hk]; push_cast; ring
    rw [hc]
    have hb := bern p hp1 k
    have hqk : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    have hqj : 0 ≤ (1 - p) ^ j := pow_nonneg hq0 _
    have hqk0 : 0 ≤ (1 - p) ^ k := pow_nonneg hq0 _
    have hkn : (k : ℝ) ≤ n + 1 := by rw [hk]; push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · have : (1 - p) ^ j - (1 - p) ^ j * (1 - p) ^ k = (1 - p) ^ j * (1 - (1 - p) ^ k) := by ring
      rw [this]; apply mul_nonneg hk0; apply mul_nonneg hqj; linarith
    · have e : (k : ℝ) * ((1 - p) ^ j - (1 - p) ^ j * (1 - p) ^ k)
          = (1 - p) ^ j * (k * (1 - (1 - p) ^ k)) := by ring
      rw [e]
      have h1 : k * (1 - (1 - p) ^ k) ≤ k * (k * p) := mul_le_mul_of_nonneg_left hb hk0
      have h2 : (k : ℝ) * (k * p) ≤ p * ((n : ℝ) + 1) ^ 2 := by
        have : (k : ℝ) * k ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hqj
      have h5 : 0 ≤ p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ j * (1 - p) ^ k) := by positivity
      have e2 : p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ j + (1 - p) ^ j * (1 - p) ^ k) =
          (1 - p) ^ j * (p * ((n : ℝ) + 1) ^ 2) + p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ j * (1 - p) ^ k) := by
        ring
      rw [e2]; linarith
  · obtain ⟨m, hm⟩ : ∃ m, j = (n - 1 - j) + m ∧ 1 ≤ m := ⟨2 * j + 1 - n, by omega, by omega⟩
    obtain ⟨hm, hm1⟩ := hm
    set r := n - 1 - j with hr
    have hc : (n : ℝ) - 2 * j - 1 = -(m : ℝ) := by
      have : n + m = 2 * j + 1 := by omega
      have : (n : ℝ) + m = 2 * j + 1 := by exact_mod_cast this
      linarith
    rw [hc, hm, pow_add]
    have hb := bern p hp1 m
    have hqm : (1 - p) ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    have hqr : 0 ≤ (1 - p) ^ r := pow_nonneg hq0 _
    have hqm0 : 0 ≤ (1 - p) ^ m := pow_nonneg hq0 _
    have hmn : (m : ℝ) ≤ n + 1 := by
      have : m ≤ n + 1 := by omega
      exact_mod_cast this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor
    · have : -(m : ℝ) * ((1 - p) ^ r * (1 - p) ^ m - (1 - p) ^ r)
          = m * ((1 - p) ^ r * (1 - (1 - p) ^ m)) := by ring
      rw [this]; apply mul_nonneg hm0; apply mul_nonneg hqr; linarith
    · have e : -(m : ℝ) * ((1 - p) ^ r * (1 - p) ^ m - (1 - p) ^ r)
          = (1 - p) ^ r * (m * (1 - (1 - p) ^ m)) := by ring
      rw [e]
      have h1 : m * (1 - (1 - p) ^ m) ≤ m * (m * p) := mul_le_mul_of_nonneg_left hb hm0
      have h2 : (m : ℝ) * (m * p) ≤ p * ((n : ℝ) + 1) ^ 2 := by
        have : (m : ℝ) * m ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hqr
      have h5 : 0 ≤ p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ r * (1 - p) ^ m) := by positivity
      have e2 : p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ r * (1 - p) ^ m + (1 - p) ^ r) =
          (1 - p) ^ r * (p * ((n : ℝ) + 1) ^ 2) + p * ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ r * (1 - p) ^ m) := by
        ring
      rw [e2]; linarith

lemma inner_XY (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, (1 - p) ^ j * ((j : ℝ) + 1) ≤ (n + 1) * (∑ j ∈ range n, (1 - p) ^ j) / 2 ∧
    ∑ j ∈ range n, (1 - p) ^ j * ((n - j : ℕ) : ℝ) ≤
      (n + 1) * (∑ j ∈ range n, (1 - p) ^ j) / 2 +
        p * ((n : ℝ) + 1) ^ 2 * (∑ j ∈ range n, (1 - p) ^ j) / 2 := by
  set S := ∑ j ∈ range n, (1 - p) ^ j with hS
  set X := ∑ j ∈ range n, (1 - p) ^ j * ((j : ℝ) + 1) with hX
  set Y := ∑ j ∈ range n, (1 - p) ^ j * ((n - j : ℕ) : ℝ) with hY
  have hsum : X + Y = (n + 1) * S := by
    rw [hX, hY, hS, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [Nat.cast_sub hj.le]; ring
  set g : ℕ → ℝ := fun j => (1 - p) ^ j * ((n : ℝ) - 2 * j - 1) with hg
  have hD : Y - X = ∑ j ∈ range n, g j := by
    rw [hX, hY, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [Nat.cast_sub hj.le, hg]; ring
  have hrefl := Finset.sum_range_reflect g n
  have h2D : 2 * (Y - X) = ∑ j ∈ range n,
      ((n : ℝ) - 2 * j - 1) * ((1 - p) ^ j - (1 - p) ^ (n - 1 - j)) := by
    rw [two_mul]
    nth_rewrite 1 [hD]
    rw [← hrefl, hD, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp only [hg]
    have : ((n - 1 - j : ℕ) : ℝ) = n - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have hS2 : ∑ j ∈ range n, ((1 - p) ^ j + (1 - p) ^ (n - 1 - j)) = 2 * S := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => (1 - p) ^ j) n, hS]; ring
  have hlo : 0 ≤ 2 * (Y - X) := by
    rw [h2D]
    apply Finset.sum_nonneg
    intro j hj
    exact (pair_term p hp0 hp1 n j (mem_range.1 hj)).1
  have hhi : 2 * (Y - X) ≤ p * ((n : ℝ) + 1) ^ 2 * (2 * S) := by
    rw [h2D, ← hS2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (pair_term p hp0 hp1 n j (mem_range.1 hj)).2
  constructor
  · nlinarith
  · nlinarith

lemma mass_n (p : ℝ) (n : ℕ) :
    p * (1 - p) ^ (n * (n - 1) / 2) * (∑ j ∈ range n, (1 - p) ^ j) =
      (1 - p) ^ (n * (n - 1) / 2) - (1 - p) ^ ((n + 1) * (n + 1 - 1) / 2) := by
  rw [T_succ, pow_add]
  have := geom_p p n
  linear_combination (1 - p) ^ (n * (n - 1) / 2) * this

lemma summation_by_parts (a : ℕ → ℝ) (B : ℕ) :
    ∑ n ∈ range B, ((n : ℝ) + 1) * (a n - a (n + 1)) = ∑ n ∈ range B, a n - B * a B := by
  induction B with
  | zero => simp
  | succ B ih => rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring

lemma regroup (h : ℕ → ℝ) (B : ℕ) :
    ∑ n ∈ range B, ∑ j ∈ range n, h (n * (n - 1) / 2 + j) = ∑ m ∈ range (B * (B - 1) / 2), h m := by
  induction B with
  | zero => simp
  | succ B ih => rw [sum_range_succ, ih, T_succ, Finset.sum_range_add]

lemma geom_moment (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (M : ℕ) :
    ∑ m ∈ range M, p * (1 - p) ^ m * (4 * (m : ℝ) + 8) ≤ 4 / p + 8 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hid : ∀ M : ℕ, ∑ m ∈ range M, (m : ℝ) * ((1 - p) ^ m - (1 - p) ^ (m + 1)) + M * (1 - p) ^ M
      = ∑ m ∈ range M, (1 - p) ^ m - 1 + (1 - p) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, sum_range_succ]
      push_cast
      linear_combination ih
  have hS := geom_p p M
  have hqM : 0 ≤ (1 - p) ^ M := pow_nonneg hq0 _
  have hqM1 : (1 - p) ^ M ≤ 1 := pow_le_one₀ hq0 (by linarith)
  have hSle : ∑ m ∈ range M, (1 - p) ^ m ≤ 1 / p := by
    rw [le_div_iff₀ hp0]; linarith
  have h1 := hid M
  have hmom : ∑ m ∈ range M, (m : ℝ) * ((1 - p) ^ m - (1 - p) ^ (m + 1)) ≤ 1 / p := by
    have : (0 : ℝ) ≤ M * (1 - p) ^ M := by positivity
    linarith
  have e1 : ∑ m ∈ range M, p * (1 - p) ^ m * (4 * (m : ℝ) + 8)
      = 4 * ∑ m ∈ range M, (m : ℝ) * ((1 - p) ^ m - (1 - p) ^ (m + 1))
        + 8 * ((∑ m ∈ range M, (1 - p) ^ m) * p) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [e1, hS]
  have : 4 * (1 / p) = 4 / p := by ring
  linarith

lemma exp_bound (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (s : ℕ) :
    (1 - p) ^ ((s + 2) * (s + 2 - 1) / 2) ≤ Real.exp (-(p / 2) * ((s : ℝ) + 1) ^ 2) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  set k := (s + 2) * (s + 2 - 1) / 2 with hk
  have h2k : 2 * k = (s + 1) * (s + 2) := by
    have e : (s + 2) * (s + 2 - 1) = (s + 1) * (s + 1 + 1) := by
      rw [show s + 2 - 1 = s + 1 by omega]; ring
    rw [hk, e]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (s + 1))
  have h2kR : 2 * (k : ℝ) = ((s : ℝ) + 1) * ((s : ℝ) + 2) := by exact_mod_cast h2k
  have hq : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ k ≤ Real.exp (-p) ^ k := pow_le_pow_left₀ hq0 hq k
    _ = Real.exp (k * (-p)) := (Real.exp_nat_mul (-p) k).symm
    _ ≤ Real.exp (-(p / 2) * ((s : ℝ) + 1) ^ 2) := by
      apply Real.exp_le_exp.2
      nlinarith

lemma gauss_sum (p : ℝ) (hp0 : 0 < p) (B : ℕ) :
    ∑ s ∈ range B, Real.exp (-(p / 2) * ((s : ℝ) + 1) ^ 2) ≤ Real.sqrt (Real.pi / (p / 2)) / 2 := by
  have hb : 0 < p / 2 := by positivity
  set f : ℝ → ℝ := fun x => Real.exp (-(p / 2) * x ^ 2) with hf
  have hanti : AntitoneOn f (Set.Icc 0 (0 + (B : ℝ))) := by
    intro x hx y hy hxy
    simp only [hf]
    apply Real.exp_le_exp.2
    have : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1]
    nlinarith
  have h1 := hanti.sum_le_integral
  have h2 : ∫ x in (0 : ℝ)..0 + B, f x ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [zero_add, intervalIntegral.integral_of_le (by positivity)]
    apply MeasureTheory.setIntegral_mono_set
    · exact (integrable_exp_neg_mul_sq hb).integrableOn
    · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
    · exact Filter.Eventually.of_forall (fun x hx => hx.1)
  have h3 : ∫ x in Set.Ioi (0 : ℝ), f x = Real.sqrt (Real.pi / (p / 2)) / 2 := by
    simp only [hf]; exact integral_gaussian_Ioi (p / 2)
  have h4 : ∑ i ∈ range B, f (0 + ((i + 1 : ℕ) : ℝ)) = ∑ s ∈ range B, Real.exp (-(p / 2) * ((s : ℝ) + 1) ^ 2) := by
    apply Finset.sum_congr rfl; intro i _; simp [hf]
  linarith

lemma a_sum (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (B : ℕ) :
    ∑ n ∈ range B, (1 - p) ^ (n * (n - 1) / 2) ≤ 2 + Real.sqrt (Real.pi / (p / 2)) / 2 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hsub : ∑ n ∈ range B, (1 - p) ^ (n * (n - 1) / 2) ≤ ∑ n ∈ range (B + 2), (1 - p) ^ (n * (n - 1) / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun _ _ _ => pow_nonneg hq0 _)
  rw [sum_range_succ', sum_range_succ'] at hsub
  have hg := gauss_sum p hp0 B
  have hb : ∑ i ∈ range B, (1 - p) ^ ((i + 1 + 1) * (i + 1) / 2) ≤
      ∑ s ∈ range B, Real.exp (-(p / 2) * ((s : ℝ) + 1) ^ 2) :=
    Finset.sum_le_sum (fun s _ => by
      have := exp_bound p hp0 hp1 s
      rwa [show s + 2 - 1 = s + 1 by omega, show s + 2 = s + 1 + 1 by omega] at this)
  simp at hsub
  linarith

lemma kern_expand (p : ℝ) (B : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ d ∈ stepSet B, stepKernel p d * f d =
      ∑ n ∈ range B, ∑ j ∈ range n,
        p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * f (j + 1, n - j) := by
  rw [reindex B (fun d => stepKernel p d * f d)]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro j hj
  unfold stepKernel
  rw [scan_eq (mem_range.1 hj), pow_add]; ring

lemma sq_le_T (n j : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 * (((n * (n - 1) / 2 + j : ℕ)) : ℝ) + 8 := by
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases n with _ | m
  · simp; nlinarith
  · have h2 : 2 * ((m + 1) * (m + 1 - 1) / 2) = (m + 1) * m := by
      rw [show m + 1 - 1 = m by omega, mul_comm (m + 1) m]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
    have h2R : 2 * ((((m + 1) * (m + 1 - 1) / 2 : ℕ)) : ℝ) = ((m : ℝ) + 1) * m := by
      exact_mod_cast h2
    push_cast at h2R ⊢
    nlinarith

lemma M2_bound (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (B : ℕ) :
    ∑ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * ((n : ℝ) + 1) ^ 2
      ≤ 4 / p + 8 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  calc _ ≤ ∑ n ∈ range B, ∑ j ∈ range n,
          p * (1 - p) ^ (n * (n - 1) / 2 + j) * (4 * (((n * (n - 1) / 2 + j : ℕ)) : ℝ) + 8) := by
        apply Finset.sum_le_sum; intro n _
        apply Finset.sum_le_sum; intro j _
        rw [pow_add, ← mul_assoc]
        apply mul_le_mul_of_nonneg_left (sq_le_T n j)
        positivity
    _ = ∑ m ∈ range (B * (B - 1) / 2), p * (1 - p) ^ m * (4 * (m : ℝ) + 8) :=
        regroup (fun m => p * (1 - p) ^ m * (4 * (m : ℝ) + 8)) B
    _ ≤ 4 / p + 8 := geom_moment p hp0 hp1 _

lemma sqrt_id (p : ℝ) (hp0 : 0 < p) :
    Real.sqrt (Real.pi / (8 * p)) = Real.sqrt (Real.pi / (p / 2)) / 4 := by
  rw [show Real.pi / (8 * p) = (Real.pi / (p / 2)) / 4 ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

end GKM

open GKM in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (B : ℕ) :
    ∑ d ∈ stepSet B, stepKernel p d = 1 - (1 - p) ^ (B * (B - 1) / 2) ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ≤ 1 + Real.sqrt (Real.pi / (8 * p)) ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.2 : ℝ) ≤ 7 + Real.sqrt (Real.pi / (8 * p)) ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ^ 2 ≤ 4 / p + 8 ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.2 : ℝ) ^ 2 ≤ 4 / p + 8 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  set A : ℕ → ℝ := fun n => (1 - p) ^ (n * (n - 1) / 2) with hA
  have hmass : ∀ n, p * A n * (∑ j ∈ range n, (1 - p) ^ j) = A n - A (n + 1) := fun n => mass_n p n
  have hA0 : ∀ n, 0 ≤ A n := fun n => pow_nonneg hq0 _
  have hM1 : ∑ n ∈ range B, ((n : ℝ) + 1) * (A n - A (n + 1)) ≤ 2 + Real.sqrt (Real.pi / (p / 2)) / 2 := by
    rw [summation_by_parts]
    have := a_sum p hp0 hp1 B
    have : 0 ≤ (B : ℝ) * A B := mul_nonneg (Nat.cast_nonneg _) (hA0 B)
    simp only [hA] at *
    linarith
  have hM2 : ∑ n ∈ range B, ((n : ℝ) + 1) ^ 2 * (A n - A (n + 1)) ≤ 4 / p + 8 := by
    have h := M2_bound p hp0 hp1 B
    have e : ∑ n ∈ range B, ((n : ℝ) + 1) ^ 2 * (A n - A (n + 1)) =
        ∑ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * ((n : ℝ) + 1) ^ 2 := by
      apply Finset.sum_congr rfl; intro n _
      rw [← hmass n, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; simp only [hA]; ring
    rw [e]; exact h
  have hsq := sqrt_id p hp0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := kern_expand p B (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    have e : ∀ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j = A n - A (n + 1) := by
      intro n _; rw [← hmass n, Finset.mul_sum]
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub']
    simp [hA]
  · rw [kern_expand]
    have step : ∀ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * (((j + 1, n - j) : ℕ × ℕ).1 : ℝ)
        ≤ ((n : ℝ) + 1) * (A n - A (n + 1)) / 2 := by
      intro n _
      have hX := (inner_XY p hp0 hp1 n).1
      rw [← hmass n]
      have e : ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * (((j + 1, n - j) : ℕ × ℕ).1 : ℝ)
          = p * A n * ∑ j ∈ range n, (1 - p) ^ j * ((j : ℝ) + 1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp only [hA]; push_cast; ring
      rw [e]
      have hpA : 0 ≤ p * A n := mul_nonneg hp0.le (hA0 n)
      have := mul_le_mul_of_nonneg_left hX hpA
      linarith
    have := Finset.sum_le_sum step
    rw [← Finset.sum_div] at this
    linarith
  · rw [kern_expand]
    have step : ∀ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * (((j + 1, n - j) : ℕ × ℕ).2 : ℝ)
        ≤ ((n : ℝ) + 1) * (A n - A (n + 1)) / 2 + p * (((n : ℝ) + 1) ^ 2 * (A n - A (n + 1))) / 2 := by
      intro n _
      have hY := (inner_XY p hp0 hp1 n).2
      rw [← hmass n]
      have e : ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * (((j + 1, n - j) : ℕ × ℕ).2 : ℝ)
          = p * A n * ∑ j ∈ range n, (1 - p) ^ j * ((n - j : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp only [hA]; ring
      rw [e]
      have hpA : 0 ≤ p * A n := mul_nonneg hp0.le (hA0 n)
      have := mul_le_mul_of_nonneg_left hY hpA
      nlinarith
    have := Finset.sum_le_sum step
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum] at this
    have h3 : p * ∑ n ∈ range B, ((n : ℝ) + 1) ^ 2 * (A n - A (n + 1)) ≤ p * (4 / p + 8) :=
      mul_le_mul_of_nonneg_left hM2 hp0.le
    have h4 : p * (4 / p + 8) = 4 + 8 * p := by field_simp
    linarith
  · rw [kern_expand]
    have step : ∀ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * (((j + 1, n - j) : ℕ × ℕ).1 : ℝ) ^ 2
        ≤ ((n : ℝ) + 1) ^ 2 * (A n - A (n + 1)) := by
      intro n _
      rw [← hmass n, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hjn : (j : ℝ) + 1 ≤ n + 1 := by
        have := mem_range.1 hj; have : (j : ℝ) < n := by exact_mod_cast this
        linarith
      simp only [hA]; push_cast
      have h0 : 0 ≤ p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j := by positivity
      have : ((j : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    linarith [Finset.sum_le_sum step]
  · rw [kern_expand]
    have step : ∀ n ∈ range B, ∑ j ∈ range n, p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j * (((j + 1, n - j) : ℕ × ℕ).2 : ℝ) ^ 2
        ≤ ((n : ℝ) + 1) ^ 2 * (A n - A (n + 1)) := by
      intro n _
      rw [← hmass n, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hjn : ((n - j : ℕ) : ℝ) ≤ n + 1 := by
        have : n - j ≤ n + 1 := by omega
        exact_mod_cast this
      simp only [hA]
      have h0 : 0 ≤ p * (1 - p) ^ (n * (n - 1) / 2) * (1 - p) ^ j := by positivity
      have hnn : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((n - j : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    linarith [Finset.sum_le_sum step]
