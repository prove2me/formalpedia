-- Prove2me | solution 1 for DPVerify.integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T21:57:10.564646+00:00
-- url     : https://prove2.me/submissions/00f3dc62-7185-4e9b-b8f8-90e66ec810be

import Mathlib
import Definitions.hex_43.hex_3b.Def_DPVerify_gridMean


open DPVerify

private lemma ib_integral (κ : ℝ) (hκ : 0 < κ) (p : ℝ) (hp : 0 < p) :
    ∫ u in (0 : ℝ)..1, p / (u ^ 2 / κ ^ 2 + p ^ 2) = κ * Real.arctan (1 / (κ * p)) := by
  have hκp : 0 < κ * p := mul_pos hκ hp
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => κ * Real.arctan (u / (κ * p))) (p / (x ^ 2 / κ ^ 2 + p ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => u / (κ * p)) (1 / (κ * p)) x := by
      simpa using (hasDerivAt_id x).div_const (κ * p)
    have h2 := (h1.arctan).const_mul κ
    refine h2.congr_deriv ?_
    have : x ^ 2 / κ ^ 2 + p ^ 2 ≠ 0 := by positivity
    have : 1 + (x / (κ * p)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous fun u : ℝ => p / (u ^ 2 / κ ^ 2 + p ^ 2) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro u; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp

private lemma ib_atan_le (κ : ℝ) (hκ : 0 < κ) (y : ℝ) : κ * Real.arctan y ≤ κ * Real.pi := by
  apply mul_le_mul_of_nonneg_left _ hκ.le
  linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos]

theorem solution (κ : ℝ) (hκ : 0 < κ) (L : ℕ) (hL : 1 ≤ L) :
    (∀ p : ℝ, 0 ≤ p →
      gridMean L (fun u => p / (u ^ 2 / κ ^ 2 + p ^ 2)) ≤
        ∫ u in (0 : ℝ)..1, p / (u ^ 2 / κ ^ 2 + p ^ 2) ∧
      ∫ u in (0 : ℝ)..1, p / (u ^ 2 / κ ^ 2 + p ^ 2) ≤ κ * Real.pi) ∧
    (∀ p : ℝ, 0 < p →
      ∫ u in (0 : ℝ)..1, p / (u ^ 2 / κ ^ 2 + p ^ 2) = κ * Real.arctan (1 / (κ * p)) ∧
      κ * Real.arctan (1 / (κ * p)) ≤ κ * Real.pi) := by
  refine ⟨fun p hp => ?_, fun p hp => ⟨ib_integral κ hκ p hp, ib_atan_le κ hκ _⟩⟩
  rcases hp.eq_or_lt with rfl | hp
  · simp [gridMean, Real.pi_pos.le, hκ.le, mul_nonneg]
  refine ⟨?_, by rw [ib_integral κ hκ p hp]; exact ib_atan_le κ hκ _⟩
  set f : ℝ → ℝ := fun u => p / (u ^ 2 / κ ^ 2 + p ^ 2) with hf
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hanti : AntitoneOn (fun x => f (x / L)) (Set.Icc 0 (0 + (L : ℝ))) := by
    intro a ha b hb hab
    simp only [hf]
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    have h1 : 0 ≤ a / L := div_nonneg ha.1 hLpos.le
    have h2 : a / L ≤ b / L := div_le_div_of_nonneg_right hab hLpos.le
    have : (a / L) ^ 2 ≤ (b / L) ^ 2 := pow_le_pow_left₀ h1 h2 2
    have hk2 : 0 < κ ^ 2 := by positivity
    linarith [div_le_div_of_nonneg_right this hk2.le]
  have hsum := hanti.sum_le_integral
  rw [zero_add, intervalIntegral.integral_comp_div f hLpos.ne', zero_div, div_self hLpos.ne',
    smul_eq_mul] at hsum
  unfold gridMean
  have hre : ∑ k ∈ Finset.Icc 1 L, f ((k : ℝ) / L) =
      ∑ i ∈ Finset.range L, f ((0 + ((i + 1 : ℕ) : ℝ)) / L) := by
    simp only [zero_add]
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := fun k : ℕ => f ((k : ℝ) / L)) 0 L 1]
    rfl
  rw [hre]
  rw [one_div, inv_mul_le_iff₀ hLpos]
  exact hsum
