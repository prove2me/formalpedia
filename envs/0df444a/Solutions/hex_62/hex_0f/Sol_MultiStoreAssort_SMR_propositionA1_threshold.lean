-- Prove2me | solution 1 for MultiStoreAssort.SMR.propositionA1_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:12.046492+00:00
-- url     : https://prove2.me/submissions/6e346aad-6dd5-4232-95ed-4aa5357e36b1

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
set_option autoImplicit false
set_option linter.unusedVariables false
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


namespace Round4SMR
open MultiStoreAssort.SMR
noncomputable def threshold {n : ℕ} (r : Fin n → ℝ) (R : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => R < r k)
lemma point_le {n : ℕ} (r v : Fin n → ℝ) (S2 T : Finset (Fin n)) (β : Fin n → ℝ)
    (hv : ∀ k, 0 < v k) (hb1 : ∀ k, β k ≤ 1) (R : ℝ) (k : Fin n) :
    (r k - R) * v k * weight S2 T β k ≤
      (r k - R) * v k * weight S2 (threshold r R) β k := by
  classical
  by_cases hk : R < r k
  · have hc : 0 ≤ (r k - R) * v k := mul_nonneg (sub_nonneg.mpr hk.le) (hv k).le
    have hw : weight S2 (threshold r R) β k = 1 := by simp [weight, threshold, hk]
    rw [hw, mul_one]
    exact mul_le_of_le_one_right hc (weight_le_one S2 T β hb1 k)
  · have hc : (r k - R) * v k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hk)) (hv k).le
    have hw : weight S2 (threshold r R) β k ≤ weight S2 T β k := by
      by_cases hT : k ∈ T <;> by_cases h2 : k ∈ S2
      · simpa [weight, threshold, hk, hT, h2] using hb1 k
      · simp [weight, threshold, hk, hT, h2]
      · simp [weight, threshold, hk, hT, h2]
      · simp [weight, threshold, hk, hT, h2]
    exact mul_le_mul_of_nonpos_left hw hc
lemma score_split {n : ℕ} (r v : Fin n → ℝ) (S2 T : Finset (Fin n)) (β : Fin n → ℝ) (R : ℝ) :
    (∑ k, (r k - R) * v k * weight S2 T β k) =
      (∑ k, r k * v k * weight S2 T β k) - R * ∑ k, v k * weight S2 T β k := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)
lemma score_at_value {n : ℕ} (r v : Fin n → ℝ) (S2 T : Finset (Fin n)) (β : Fin n → ℝ)
    (hv : ∀ k, 0 < v k) (hb : ∀ k, 0 ≤ β k) :
    (∑ k, (r k - revA1 r v S2 β T) * v k * weight S2 T β k) = revA1 r v S2 β T := by
  have hd := denominator_pos v S2 T β hv hb
  have h : revA1 r v S2 β T * (1 + ∑ k, v k * weight S2 T β k) =
      ∑ k, r k * v k * weight S2 T β k := by
    rw [revenue, div_mul_cancel₀ _ hd.ne']
  rw [score_split]
  nlinarith
lemma threshold_dominates {n : ℕ} (r v : Fin n → ℝ) (S2 T : Finset (Fin n)) (β : Fin n → ℝ)
    (hv : ∀ k, 0 < v k) (hb0 : ∀ k, 0 ≤ β k) (hb1 : ∀ k, β k ≤ 1) :
    revA1 r v S2 β T ≤ revA1 r v S2 β (threshold r (revA1 r v S2 β T)) := by
  let R := revA1 r v S2 β T
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => point_le r v S2 T β hv hb1 R k)
  have hval := score_at_value r v S2 T β hv hb0
  change (∑ k, (r k - R) * v k * weight S2 T β k) = R at hval
  rw [hval, score_split] at hsum
  change R ≤ revA1 r v S2 β (threshold r R)
  rw [revenue, le_div_iff₀ (denominator_pos v S2 _ β hv hb0)]
  nlinarith
lemma value_lt_top {n : ℕ} (r v : Fin n → ℝ) (S2 T : Finset (Fin n)) (β : Fin n → ℝ)
    (hr : StrictAnti r) (hrpos : ∀ k, 0 < r k) (hv : ∀ k, 0 < v k)
    (hb0 : ∀ k, 0 ≤ β k) (hn : 0 < n) :
    revA1 r v S2 β T < r ⟨0, hn⟩ := by
  have hd := denominator_pos v S2 T β hv hb0
  have hp := hrpos ⟨0, hn⟩
  have hnum : (∑ k, r k * v k * weight S2 T β k) ≤
      r ⟨0, hn⟩ * ∑ k, v k * weight S2 T β k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hrk : r k ≤ r ⟨0, hn⟩ := hr.antitone (by simp only [Fin.le_def]; omega)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hrk (mul_nonneg (hv k).le (weight_nonneg S2 T β hb0 k))
  rw [revenue, div_lt_iff₀ hd]
  nlinarith
lemma threshold_ordered {n : ℕ} (r : Fin n → ℝ) (hr : StrictAnti r) (hn : 0 < n)
    (R : ℝ) (hR : R < r ⟨0, hn⟩) : IsRevenueOrdered (threshold r R) := by
  classical
  let A := threshold r R
  have hnA : A.Nonempty := ⟨⟨0, hn⟩, by simp [A, threshold, hR]⟩
  let m := A.max' hnA
  have hm : m ∈ A := Finset.max'_mem A hnA
  have hRm : R < r m := by simpa only [A, threshold, Finset.mem_filter, Finset.mem_univ, true_and] using hm
  refine ⟨m.val + 1, by omega, Nat.succ_le_of_lt m.isLt, ?_⟩
  ext k
  constructor
  · intro hk
    have hkm : k ≤ m := Finset.le_max' A k hk
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_of_le hkm
  · intro hk
    have hk' : k.val < m.val + 1 := by
      simpa only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    have hkm : k ≤ m := Nat.le_of_lt_succ hk'
    have hRk := hRm.trans_le (hr.antitone hkm)
    simpa only [threshold, Finset.mem_filter, Finset.mem_univ, true_and] using hRk
end Round4SMR

open MultiStoreAssort.SMR in
theorem solution {n : ℕ} (r v : Fin n → ℝ) (S2 : Finset (Fin n)) (β : Fin n → ℝ)
    (hr : StrictAnti r) (hrpos : ∀ k, 0 < r k) (hv : ∀ k, 0 < v k)
    (hβ0 : ∀ k, 0 ≤ β k) (hβ1 : ∀ k, β k ≤ 1) (hn : 0 < n) :
    (∃ S : Finset (Fin n), IsRevenueOrdered S ∧ ∀ T, revA1 r v S2 β T ≤ revA1 r v S2 β S) ∧
      ((∀ k, β k < 1) → ∀ S : Finset (Fin n), IsSstarM r v S2 β S →
        ∀ i : Fin n, revA1 r v S2 β S < r i ↔ i ∈ S)  := by
  classical
  constructor
  · obtain ⟨T, _, hT⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
      (revA1 r v S2 β) Finset.univ_nonempty
    let A := Round4SMR.threshold r (revA1 r v S2 β T)
    refine ⟨A, Round4SMR.threshold_ordered r hr hn _
      (Round4SMR.value_lt_top r v S2 T β hr hrpos hv hβ0 hn), ?_⟩
    intro U
    exact (hT U (Finset.mem_univ U)).trans (Round4SMR.threshold_dominates r v S2 T β hv hβ0 hβ1)
  · intro hβlt S hS
    let R := revA1 r v S2 β S
    let A := Round4SMR.threshold r R
    have hAord : IsRevenueOrdered A := Round4SMR.threshold_ordered r hr hn R
      (Round4SMR.value_lt_top r v S2 S β hr hrpos hv hβ0 hn)
    have hRA : R ≤ revA1 r v S2 β A :=
      Round4SMR.threshold_dominates r v S2 S β hv hβ0 hβ1
    have hAe : revA1 r v S2 β A = R := le_antisymm (hS.2.1 A) hRA
    have hsub : A ⊆ S := by
      intro k hk
      by_contra hnot
      have hrk : R < r k := by
        simpa only [A, Round4SMR.threshold, Finset.mem_filter, Finset.mem_univ, true_and] using hk
      have hwA : Round4SMR.weight S2 A β k = 1 := by simp [Round4SMR.weight, hk]
      have hwS : Round4SMR.weight S2 S β k < 1 := by
        by_cases h2 : k ∈ S2
        · simpa [Round4SMR.weight, hnot, h2] using hβlt k
        · simp [Round4SMR.weight, hnot, h2]
      have hc : 0 < (r k - R) * v k := mul_pos (sub_pos.mpr hrk) (hv k)
      have hterm : (r k - R) * v k * Round4SMR.weight S2 S β k <
          (r k - R) * v k * Round4SMR.weight S2 A β k := by
        rw [hwA]
        exact mul_lt_mul_of_pos_left hwS hc
      have hsum := Finset.sum_lt_sum
        (fun j (_ : j ∈ Finset.univ) => Round4SMR.point_le r v S2 S β hv hβ1 R j)
        ⟨k, Finset.mem_univ k, hterm⟩
      have hsumS : (∑ j, (r j - R) * v j * Round4SMR.weight S2 S β j) = R :=
        Round4SMR.score_at_value r v S2 S β hv hβ0
      have hsumA : (∑ j, (r j - R) * v j * Round4SMR.weight S2 A β j) = R := by
        simpa only [hAe] using Round4SMR.score_at_value r v S2 A β hv hβ0
      change (∑ j, (r j - R) * v j * Round4SMR.weight S2 S β j) <
        ∑ j, (r j - R) * v j * Round4SMR.weight S2 A β j at hsum
      rw [hsumS, hsumA] at hsum
      exact lt_irrefl _ hsum
    have hAopt : ∀ U, revA1 r v S2 β U ≤ revA1 r v S2 β A := by
      intro U
      rw [hAe]
      exact hS.2.1 U
    have hcard : S.card ≤ A.card := hS.2.2 A hAord hAopt
    have heq : S = A := (Finset.eq_of_subset_of_card_le hsub hcard).symm
    intro i
    change R < r i ↔ i ∈ S
    rw [heq]
    simp only [A, Round4SMR.threshold, Finset.mem_filter, Finset.mem_univ, true_and]
