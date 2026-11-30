-- Prove2me | solution 1 for SumsDifferences.eq_of_gibbs_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:54.673848+00:00
-- url     : https://prove2.me/submissions/c1d256fc-54b3-43a4-b15f-80e35cf607f1

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hsum : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i)
    (heq : entropy s p = ∑ i ∈ s, -(p i * Real.log (q i))) :
    ∀ i ∈ s, q i = p i := by
  classical
  -- the pointwise slack of the proof of `entropy_le_of_gibbs`
  set g : ι → ℝ := fun i =>
    (q i - p i) - (Real.negMulLog (p i) - -(p i * Real.log (q i))) with hg
  have hgnn : ∀ i ∈ s, 0 ≤ g i := by
    intro i hi
    rcases eq_or_lt_of_le (hp i hi) with h | h
    · have hp0 : p i = 0 := h.symm
      simp only [hg, hp0]
      simpa using hq0 i hi
    · have hqi := hq i hi h
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hqi) (ne_of_gt h)] at hlog
      have hmul : p i * (Real.log (q i) - Real.log (p i)) ≤ p i * (q i / p i - 1) :=
        mul_le_mul_of_nonneg_left hlog h.le
      have h2 : p i * (q i / p i - 1) = q i - p i := by field_simp
      simp only [hg, Real.negMulLog]
      nlinarith
  have hgsum : ∑ i ∈ s, g i = ∑ i ∈ s, q i - ∑ i ∈ s, p i := by
    simp only [hg]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have : ∑ i ∈ s, Real.negMulLog (p i) = entropy s p := rfl
    rw [this, heq]
    ring
  have hle : ∑ i ∈ s, g i ≤ 0 := by rw [hgsum]; linarith
  have hge : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg hgnn
  have hzero : ∀ i ∈ s, g i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hgnn).mp (le_antisymm hle hge)
  intro i hi
  have hi0 := hzero i hi
  rcases eq_or_lt_of_le (hp i hi) with h | h
  · have hp0 : p i = 0 := h.symm
    rw [hp0]
    simp only [hg, hp0] at hi0
    simpa using hi0
  · have hqi := hq i hi h
    have hpne : p i ≠ 0 := ne_of_gt h
    by_contra hne
    -- strict Gibbs at the index `i`
    have hne1 : q i / p i ≠ 1 := by
      intro hone
      rw [div_eq_one_iff_eq hpne] at hone
      exact hne hone
    have hlog : Real.log (q i / p i) < q i / p i - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) hne1
    rw [Real.log_div (ne_of_gt hqi) (ne_of_gt h)] at hlog
    have hmul : p i * (Real.log (q i) - Real.log (p i)) < p i * (q i / p i - 1) :=
      mul_lt_mul_of_pos_left hlog h
    have h2 : p i * (q i / p i - 1) = q i - p i := by field_simp
    simp only [hg, Real.negMulLog] at hi0
    nlinarith
end SumsDifferences
