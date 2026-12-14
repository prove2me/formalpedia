-- Prove2me | solution 1 for OAI.NumberTheory.ABC.abc
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T15:14:49.988262+00:00
-- url     : https://prove2.me/submissions/2519a4f9-34a4-46c8-8ce0-4df0fd51f9da
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_bf.hex_e6.Def_ABCRadical
import Theorems.hex_2c.hex_7c.Thm_OAI_NumberTheory_ABC_abc_variants_lt_constant_mul

open OAI.NumberTheory.ABC in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  obtain ⟨K, hK⟩ := abc.variants.lt_constant_mul (ε / 2) (by positivity)
  set R : ℝ := |K| ^ (2 / ε) with hR
  set N : ℝ := |K| * (R ^ (1 + ε / 2)) with hN
  have hfin : (Set.Iio (⌈N⌉₊ + 1) ×ˢ Set.Iio (⌈N⌉₊ + 1) ×ˢ Set.Iio (⌈N⌉₊ + 1) : Set (ℕ × ℕ × ℕ)).Finite :=
    (Set.finite_Iio _).prod ((Set.finite_Iio _).prod (Set.finite_Iio _))
  refine hfin.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, hadd, hlt⟩
  have hk := hK a b c ha hb hc hcop hadd
  have hrad : 1 ≤ radical (a * b * c) := by
    have : 0 < radical (a * b * c) := by
      unfold radical
      exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    omega
  set r : ℝ := (radical (a * b * c) : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact_mod_cast hrad
  have hr0 : 0 < r := by linarith
  have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hp : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have h1 : r ^ (ε / 2) < |K| := by
    have : r ^ (1 + ε / 2) * r ^ (ε / 2) < |K| * r ^ (1 + ε / 2) := by
      have h2 : K * r ^ (1 + ε / 2) ≤ |K| * r ^ (1 + ε / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) hp.le
      have h3 : r ^ (1 + ε) < K * r ^ (1 + ε / 2) := lt_trans hlt hk
      linarith [hsplit]
    nlinarith
  have hrR : r < R := by
    have h4 : (r ^ (ε / 2)) ^ (2 / ε) < |K| ^ (2 / ε) :=
      Real.rpow_lt_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul hr0.le] at h4
    have : ε / 2 * (2 / ε) = 1 := by field_simp
    rw [this, Real.rpow_one] at h4
    exact h4
  have hcN : (c : ℝ) < N := by
    have h5 : r ^ (1 + ε / 2) ≤ R ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hr0.le hrR.le (by positivity)
    have h6 : K * r ^ (1 + ε / 2) ≤ |K| * R ^ (1 + ε / 2) :=
      calc K * r ^ (1 + ε / 2) ≤ |K| * r ^ (1 + ε / 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) hp.le
        _ ≤ |K| * R ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left h5 (abs_nonneg K)
    -- strictness from hk
    have := hk
    exact lt_of_lt_of_le hk h6
  have hcle : c < ⌈N⌉₊ + 1 := by
    have := Nat.le_ceil N
    have : (c : ℝ) < (⌈N⌉₊ : ℝ) + 1 := by linarith
    exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Iio]
  refine ⟨by omega, by omega, hcle⟩
