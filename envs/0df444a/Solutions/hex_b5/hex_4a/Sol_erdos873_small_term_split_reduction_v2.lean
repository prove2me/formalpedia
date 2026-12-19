-- Prove2me | solution 1 for erdos873_small_term_split_reduction_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:37.610607+00:00
-- url     : https://prove2.me/submissions/e1b43eb4-56c9-4a8a-8c86-8f492528ee31

import Mathlib

open scoped Classical

theorem solution
    (h1 : ∀ (a : ℕ → ℕ) (k₀ k : ℕ) (X δ : ℝ), 0 < a 0 → StrictMono a → k₀ ≤ k → 2 ≤ k → 0 < X →
      (X ≤ (k : ℝ) → {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard = 0) ∧
      {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard ≤
        ((⌈X ^ δ⌉₊ - 1 + ((Finset.range ⌈X⌉₊).filter (fun i =>
          (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
          ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℕ∞))
    (h2 : ∀ (a : ℕ → ℕ) (δ : ℝ), 0 < δ → 0 < a 0 → StrictMono a →
      ∃ k₀ : ℕ, ∀ X : ℝ, 1 ≤ X →
        ((((Finset.range ⌈X⌉₊).filter (fun i =>
          (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
          ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℝ) ≤ X ^ δ) :
    ∀ᵉ (a : ℕ → ℕ) (ε > (0 : ℝ)), 0 < a 0 → StrictMono a →
      ∃ k, ∀ X : ℝ, 0 < X → ({i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard : EReal) < (X ^ ε).toEReal := by
  have ereal_lt_of_le_nat : ∀ {F : ℕ∞} {N : ℕ} {Z : ℝ}, F ≤ (N : ℕ∞) →
      (N : ℝ) < Z → (F : EReal) < Z.toEReal := by
    intro F N Z hF hN
    have hF_ne_top : F ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hF
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hF_ne_top
    rw [← hr] at hF ⊢
    have hr_le : r ≤ N := Nat.cast_le.mp hF
    have hr_lt : (r : ℝ) < Z := lt_of_le_of_lt (by exact_mod_cast hr_le) hN
    change ((r : ℝ) : EReal) < ((Z : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr hr_lt
  intro a ε hε ha0 hmono
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨k₀, hk₀⟩ := h2 a (ε / 2) hδ ha0 hmono
  let T : ℕ := ⌈(2 : ℝ) ^ (2 / ε)⌉₊
  let K : ℕ := max k₀ (max 2 T)
  have hk₀K : k₀ ≤ K := le_max_left _ _
  have h2K : 2 ≤ K := le_trans (le_max_left 2 T) (le_max_right _ _)
  have hTK : T ≤ K := le_trans (le_max_right 2 T) (le_max_right _ _)
  refine ⟨K, fun X hX => ?_⟩
  have hXε : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  obtain ⟨hzero, hbound⟩ := h1 a k₀ K X (ε / 2) ha0 hmono hk₀K h2K hX
  by_cases hXK : X ≤ (K : ℝ)
  · rw [hzero hXK]
    have h0 : ((0 : ℕ∞) : EReal) = ((0 : ℝ) : EReal) := by simp
    rw [h0]
    exact EReal.coe_lt_coe_iff.mpr hXε
  · push Not at hXK
    have hTKR : (T : ℝ) ≤ (K : ℝ) := by exact_mod_cast hTK
    have hpow2 : (2 : ℝ) ^ (2 / ε) ≤ X := (Nat.le_ceil _).trans (hTKR.trans hXK.le)
    have hX1 : 1 ≤ X :=
      le_trans (Real.one_le_rpow (by norm_num) (by positivity)) hpow2
    have hY2 : 2 ≤ X ^ (ε / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hpow2 hδ.le
      rw [← Real.rpow_mul (by norm_num)] at h
      have he : 2 / ε * (ε / 2) = 1 := by field_simp
      rw [he, Real.rpow_one] at h
      exact h
    have hYY : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
      rw [← Real.rpow_add hX]; ring_nf
    have hcore := hk₀ X hX1
    apply ereal_lt_of_le_nat hbound
    have hceil1 : 1 ≤ ⌈X ^ (ε / 2)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
    have hsmall : ((⌈X ^ (ε / 2)⌉₊ - 1 : ℕ) : ℝ) < X ^ (ε / 2) := by
      rw [Nat.cast_sub hceil1, Nat.cast_one]
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X ^ (ε / 2) by linarith)
      linarith
    rw [Nat.cast_add, hYY]
    nlinarith [hsmall, hcore, hY2]
