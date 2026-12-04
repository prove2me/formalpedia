-- Prove2me | solution 1 for ArbLindbladLearn.proof_theorem_3_8_coverage
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:41:10.486458+00:00
-- url     : https://prove2.me/submissions/2ef38ac7-41ec-43e7-ad8e-5156258f5c94

import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace ArbLindbladAux

open Classical

theorem sum_prod_eq {X : Type*} [Fintype X] (N : ℕ) (f : X → ℝ) :
    ∑ xs : Fin N → X, ∏ i, f (xs i) = (∑ y, f y) ^ N := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset X)) (fun _ y => f y)
  simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

theorem miss_eq {X : Type*} [Fintype X] (N : ℕ) (μ : X → ℝ) (h1 : ∑ x, μ x = 1) (x : X) :
    ∑ xs : Fin N → X, (∏ i, μ (xs i)) * (if ∀ i, xs i ≠ x then (1 : ℝ) else 0) =
      (1 - μ x) ^ N := by
  have hpt : ∀ xs : Fin N → X, (∏ i, μ (xs i)) * (if ∀ i, xs i ≠ x then (1 : ℝ) else 0) =
      ∏ i, (if xs i ≠ x then μ (xs i) else 0) := by
    intro xs
    by_cases h : ∀ i, xs i ≠ x
    · rw [if_pos h, mul_one]
      exact Finset.prod_congr rfl fun i _ => by rw [if_pos (h i)]
    · rw [if_neg h, mul_zero]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  simp_rw [hpt]
  rw [sum_prod_eq N (fun y => if y ≠ x then μ y else 0)]
  congr 1
  have h2 : ∀ y, (if y ≠ x then μ y else 0) = μ y - (if y = x then μ x else 0) := by
    intro y
    by_cases h : y = x
    · simp [h]
    · simp [h]
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, h1]
  simp

theorem side {X : Type*} [Fintype X] (μ : X → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (α δ : ℝ) (hα : 0 < α) (hδ0 : 0 < δ) (N : ℕ) (hN : α⁻¹ * Real.log (2 / (α * δ)) ≤ N) :
    ∑ xs : Fin N → X, (∏ i, μ (xs i)) *
      (∑ x ∈ Finset.univ.filter (fun x => α ≤ μ x), if ∀ i, xs i ≠ x then (1 : ℝ) else 0) ≤
      δ / 2 := by
  set H : Finset X := Finset.univ.filter (fun x => α ≤ μ x) with hH
  have hle1 : ∀ x, μ x ≤ 1 := fun x => by
    rw [← h1]; exact Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ x)
  have hswap : ∑ xs : Fin N → X, (∏ i, μ (xs i)) *
      (∑ x ∈ H, if ∀ i, xs i ≠ x then (1 : ℝ) else 0) = ∑ x ∈ H, (1 - μ x) ^ N := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => miss_eq N μ h1 x
  rw [hswap]
  rcases H.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  · obtain ⟨x0, hx0⟩ := hne
    have hx0α : α ≤ μ x0 := (Finset.mem_filter.mp hx0).2
    have hα1 : α ≤ 1 := hx0α.trans (hle1 x0)
    have hcard : (H.card : ℝ) * α ≤ 1 := by
      calc (H.card : ℝ) * α = ∑ _x ∈ H, α := by simp
        _ ≤ ∑ x ∈ H, μ x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x, μ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => h0 x
        _ = 1 := h1
    have hpow : (1 - α) ^ N ≤ α * δ / 2 := by
      have hαδ : 0 < α * δ := mul_pos hα hδ0
      have h2 : Real.log (2 / (α * δ)) ≤ α * N := by
        have := mul_le_mul_of_nonneg_left hN hα.le
        rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
      calc (1 - α) ^ N ≤ (Real.exp (-α)) ^ N :=
            pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg α) N
        _ = Real.exp (-(α * N)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (2 / (α * δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = α * δ / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
            field_simp
    calc ∑ x ∈ H, (1 - μ x) ^ N ≤ ∑ _x ∈ H, (1 - α) ^ N :=
          Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (by linarith [hle1 x])
            (by linarith [(Finset.mem_filter.mp hx).2]) N
      _ = (H.card : ℝ) * (1 - α) ^ N := by simp
      _ ≤ (H.card : ℝ) * (α * δ / 2) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = ((H.card : ℝ) * α) * (δ / 2) := by ring
      _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = δ / 2 := one_mul _

theorem core {X Z : Type*} [Fintype X] [Fintype Z]
    (μX : X → ℝ) (μZ : Z → ℝ) (hX0 : ∀ x, 0 ≤ μX x) (hX1 : ∑ x, μX x = 1)
    (hZ0 : ∀ z, 0 ≤ μZ z) (hZ1 : ∑ z, μZ z = 1) (α δ : ℝ) (hα : 0 < α) (hδ0 : 0 < δ)
    (N : ℕ) (hN : α⁻¹ * Real.log (2 / (α * δ)) ≤ N) :
    1 - δ ≤
      ∑ xs : Fin N → X, ∑ zs : Fin N → Z,
          (∏ i, μX (xs i)) * (∏ i, μZ (zs i)) *
            (if (∀ x, α ≤ μX x → ∃ i, xs i = x) ∧ (∀ z, α ≤ μZ z → ∃ i, zs i = z)
              then 1 else 0) := by
  let PX : (Fin N → X) → ℝ := fun xs => ∏ i, μX (xs i)
  let PZ : (Fin N → Z) → ℝ := fun zs => ∏ i, μZ (zs i)
  let bX : (Fin N → X) → ℝ := fun xs =>
    ∑ x ∈ Finset.univ.filter (fun x => α ≤ μX x), if ∀ i, xs i ≠ x then (1 : ℝ) else 0
  let bZ : (Fin N → Z) → ℝ := fun zs =>
    ∑ z ∈ Finset.univ.filter (fun z => α ≤ μZ z), if ∀ i, zs i ≠ z then (1 : ℝ) else 0
  have hPX : ∀ xs, 0 ≤ PX xs := fun xs => Finset.prod_nonneg fun i _ => hX0 _
  have hPZ : ∀ zs, 0 ≤ PZ zs := fun zs => Finset.prod_nonneg fun i _ => hZ0 _
  have hbX : ∀ xs, 0 ≤ bX xs := fun xs => Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  have hbZ : ∀ zs, 0 ≤ bZ zs := fun zs => Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
  have hsX : ∑ xs, PX xs = 1 := by
    simp only [PX]; rw [sum_prod_eq, hX1, one_pow]
  have hsZ : ∑ zs, PZ zs = 1 := by
    simp only [PZ]; rw [sum_prod_eq, hZ1, one_pow]
  have hsideX : ∑ xs, PX xs * bX xs ≤ δ / 2 := side μX hX0 hX1 α δ hα hδ0 N hN
  have hsideZ : ∑ zs, PZ zs * bZ zs ≤ δ / 2 := side μZ hZ0 hZ1 α δ hα hδ0 N hN
  have hpt : ∀ xs zs, PX xs * PZ zs - (PX xs * bX xs) * PZ zs - PX xs * (PZ zs * bZ zs) ≤
      PX xs * PZ zs *
        (if (∀ x, α ≤ μX x → ∃ i, xs i = x) ∧ (∀ z, α ≤ μZ z → ∃ i, zs i = z)
          then 1 else 0) := by
    intro xs zs
    have hw : 0 ≤ PX xs * PZ zs := mul_nonneg (hPX xs) (hPZ zs)
    have hind : 1 - bX xs - bZ zs ≤
        (if (∀ x, α ≤ μX x → ∃ i, xs i = x) ∧ (∀ z, α ≤ μZ z → ∃ i, zs i = z)
          then (1 : ℝ) else 0) := by
      by_cases hG : (∀ x, α ≤ μX x → ∃ i, xs i = x) ∧ (∀ z, α ≤ μZ z → ∃ i, zs i = z)
      · rw [if_pos hG]; linarith [hbX xs, hbZ zs]
      · rw [if_neg hG]
        rw [not_and_or] at hG
        rcases hG with hG | hG
        · push Not at hG
          obtain ⟨x, hx, hxi⟩ := hG
          have : (1 : ℝ) ≤ bX xs := by
            have hmem : x ∈ Finset.univ.filter (fun x => α ≤ μX x) := by simp [hx]
            calc (1 : ℝ) = (if ∀ i, xs i ≠ x then (1 : ℝ) else 0) := (if_pos hxi).symm
              _ ≤ bX xs := Finset.single_le_sum
                (f := fun x => if ∀ i, xs i ≠ x then (1 : ℝ) else 0)
                (fun y _ => by split_ifs <;> norm_num) hmem
          linarith [hbZ zs]
        · push Not at hG
          obtain ⟨z, hz, hzi⟩ := hG
          have : (1 : ℝ) ≤ bZ zs := by
            have hmem : z ∈ Finset.univ.filter (fun z => α ≤ μZ z) := by simp [hz]
            calc (1 : ℝ) = (if ∀ i, zs i ≠ z then (1 : ℝ) else 0) := (if_pos hzi).symm
              _ ≤ bZ zs := Finset.single_le_sum
                (f := fun z => if ∀ i, zs i ≠ z then (1 : ℝ) else 0)
                (fun y _ => by split_ifs <;> norm_num) hmem
          linarith [hbX xs]
    calc PX xs * PZ zs - (PX xs * bX xs) * PZ zs - PX xs * (PZ zs * bZ zs)
        = PX xs * PZ zs * (1 - bX xs - bZ zs) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hind hw
  have hsum : ∑ xs, ∑ zs, (PX xs * PZ zs - (PX xs * bX xs) * PZ zs - PX xs * (PZ zs * bZ zs)) =
      1 - (∑ xs, PX xs * bX xs) - ∑ zs, PZ zs * bZ zs := by
    have e1 : ∑ xs, ∑ zs, PX xs * PZ zs = 1 := by
      rw [← Finset.sum_mul_sum, hsX, hsZ, one_mul]
    have e2 : ∑ xs, ∑ zs, (PX xs * bX xs) * PZ zs = ∑ xs, PX xs * bX xs := by
      rw [← Finset.sum_mul_sum, hsZ, mul_one]
    have e3 : ∑ xs, ∑ zs, PX xs * (PZ zs * bZ zs) = ∑ zs, PZ zs * bZ zs := by
      rw [← Finset.sum_mul_sum, hsX, one_mul]
    simp_rw [Finset.sum_sub_distrib]
    rw [e1, e2, e3]
  calc 1 - δ ≤ 1 - (∑ xs, PX xs * bX xs) - ∑ zs, PZ zs * bZ zs := by linarith
    _ = _ := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun xs _ => Finset.sum_le_sum fun zs _ => hpt xs zs

end ArbLindbladAux

open Classical in
theorem solution {X Z : Type*} [Fintype X] [Fintype Z]
    (μX : X → ℝ) (μZ : Z → ℝ) (hX0 : ∀ x, 0 ≤ μX x) (hX1 : ∑ x, μX x = 1)
    (hZ0 : ∀ z, 0 ≤ μZ z) (hZ1 : ∑ z, μZ z = 1) (α δ : ℝ) (hα : 0 < α) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    1 - δ ≤
      ∑ xs : Fin ⌈α⁻¹ * Real.log (2 / (α * δ))⌉₊ → X,
        ∑ zs : Fin ⌈α⁻¹ * Real.log (2 / (α * δ))⌉₊ → Z,
          (∏ i, μX (xs i)) * (∏ i, μZ (zs i)) *
            (if (∀ x, α ≤ μX x → ∃ i, xs i = x) ∧ (∀ z, α ≤ μZ z → ∃ i, zs i = z)
              then 1 else 0) :=
  ArbLindbladAux.core μX μZ hX0 hX1 hZ0 hZ1 α δ hα hδ0 _ (Nat.le_ceil _)
