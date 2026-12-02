-- Prove2me | solution 1 for MultiStoreAssort.SMR.propositionA2_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:09.40816+00:00
-- url     : https://prove2.me/submissions/bc568d46-72aa-4d10-939d-0a6e233141ff

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Definitions.hex_6e.hex_0f.Def_MultiStoreAssort_SMR_Model

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Round4SMR
open MultiStoreAssort.SMR
noncomputable def weight {n : ℕ} (S2 S : Finset (Fin n)) (β : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k ∈ S then 1 else if k ∈ S2 then β k else 0
lemma weight_sum {n : ℕ} (S2 S : Finset (Fin n)) (β f : Fin n → ℝ) :
    (∑ k, f k * weight S2 S β k) = ∑ k ∈ S, f k + ∑ k ∈ S2 \ S, f k * β k := by
  classical
  have h (k : Fin n) : f k * weight S2 S β k =
      (if k ∈ S then f k else 0) + (if k ∈ S2 \ S then f k * β k else 0) := by
    by_cases hS : k ∈ S <;> by_cases hS2 : k ∈ S2 <;> simp [weight, hS, hS2]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_mem, Finset.univ_inter]
lemma revenue {n : ℕ} (r v : Fin n → ℝ) (S2 S : Finset (Fin n)) (β : Fin n → ℝ) :
    revA1 r v S2 β S = (∑ k, r k * v k * weight S2 S β k) /
      (1 + ∑ k, v k * weight S2 S β k) := by
  rw [weight_sum, weight_sum]
  simp only [revA1, add_assoc]
lemma weight_nonneg {n : ℕ} (S2 S : Finset (Fin n)) (β : Fin n → ℝ)
    (hb : ∀ k, 0 ≤ β k) (k : Fin n) : 0 ≤ weight S2 S β k := by
  unfold weight
  split_ifs
  · norm_num
  · exact hb k
  · norm_num
lemma weight_le_one {n : ℕ} (S2 S : Finset (Fin n)) (β : Fin n → ℝ)
    (hb : ∀ k, β k ≤ 1) (k : Fin n) : weight S2 S β k ≤ 1 := by
  unfold weight
  split_ifs
  · norm_num
  · exact hb k
  · norm_num
lemma denominator_pos {n : ℕ} (v : Fin n → ℝ) (S2 S : Finset (Fin n)) (β : Fin n → ℝ)
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 ≤ β k) : 0 < 1 + ∑ k, v k * weight S2 S β k := by
  have : 0 ≤ ∑ k, v k * weight S2 S β k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hv k).le (weight_nonneg S2 S β hb k)
  linarith
end Round4SMR

open MultiStoreAssort.SMR in
theorem solution {n : ℕ} (r v : Fin n → ℝ) (S2 : Finset (Fin n)) (β β' : Fin n → ℝ)
    (hr : StrictAnti r) (hrpos : ∀ k, 0 < r k) (hv : ∀ k, 0 < v k)
    (hβ0 : ∀ k, 0 ≤ β k) (hββ' : ∀ k, β k ≤ β' k) (hβ'1 : ∀ k, β' k ≤ 1) :
    ∀ T : Finset (Fin n), ∃ S : Finset (Fin n), revA1 r v S2 β' T ≤ revA1 r v S2 β S  := by
  classical
  intro T
  let R := revA1 r v S2 β' T
  let S : Finset (Fin n) := Finset.univ.filter (fun k => R < r k)
  have hb'0 : ∀ k, 0 ≤ β' k := fun k => (hβ0 k).trans (hββ' k)
  have hb1 : ∀ k, β k ≤ 1 := fun k => (hββ' k).trans (hβ'1 k)
  have hdT := Round4SMR.denominator_pos v S2 T β' hv hb'0
  have hdS := Round4SMR.denominator_pos v S2 S β hv hβ0
  have hRT : R * (1 + ∑ k, v k * Round4SMR.weight S2 T β' k) =
      ∑ k, r k * v k * Round4SMR.weight S2 T β' k := by
    dsimp only [R]
    rw [Round4SMR.revenue, div_mul_cancel₀ _ hdT.ne']
  have hpoint (k : Fin n) :
      (r k - R) * v k * Round4SMR.weight S2 T β' k ≤
        (r k - R) * v k * Round4SMR.weight S2 S β k := by
    by_cases hk : R < r k
    · have hc : 0 ≤ (r k - R) * v k := mul_nonneg (sub_nonneg.mpr hk.le) (hv k).le
      have hwS : Round4SMR.weight S2 S β k = 1 := by simp [Round4SMR.weight, S, hk]
      rw [hwS, mul_one]
      exact mul_le_of_le_one_right hc (Round4SMR.weight_le_one S2 T β' hβ'1 k)
    · have hc : (r k - R) * v k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (not_lt.mp hk)) (hv k).le
      have hw : Round4SMR.weight S2 S β k ≤ Round4SMR.weight S2 T β' k := by
        by_cases hT : k ∈ T <;> by_cases h2 : k ∈ S2
        · simpa [Round4SMR.weight, S, hk, hT, h2] using hb1 k
        · simp [Round4SMR.weight, S, hk, hT, h2]
        · simpa [Round4SMR.weight, S, hk, hT, h2] using hββ' k
        · simp [Round4SMR.weight, S, hk, hT, h2]
      exact mul_le_mul_of_nonpos_left hw hc
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpoint k)
  have hsplit (A : Finset (Fin n)) (b : Fin n → ℝ) :
      (∑ k, (r k - R) * v k * Round4SMR.weight S2 A b k) =
        (∑ k, r k * v k * Round4SMR.weight S2 A b k) -
          R * ∑ k, v k * Round4SMR.weight S2 A b k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsplit, hsplit] at hsum
  refine ⟨S, ?_⟩
  change R ≤ revA1 r v S2 β S
  rw [Round4SMR.revenue, le_div_iff₀ hdS]
  nlinarith
