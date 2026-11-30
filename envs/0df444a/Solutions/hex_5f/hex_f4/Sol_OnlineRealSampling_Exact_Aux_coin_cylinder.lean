-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.coin_cylinder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:41.421995+00:00
-- url     : https://prove2.me/submissions/fffe6e26-efc2-40eb-bdd4-3630226fb417

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

open OnlineRealSampling.Exact

namespace F2Core


instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp [fairBit, Measure.smul_apply, Measure.add_apply, ENNReal.inv_two_add_inv_two]

lemma fairBit_singleton (b : Bool) : fairBit {b} = 1 / 2 := by
  cases b <;> simp [fairBit, Measure.smul_apply, Measure.add_apply]

lemma measurable_shift (n : ℕ) : Measurable (fun ω : ℕ → Bool => fun j => ω (n + j)) := by
  fun_prop

/-- the core computation. -/
lemma cyl_shift (n : ℕ) (u : Fin n → Bool) (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    coinMeasure {ω | (∀ j : Fin n, ω j = u j) ∧ (fun j => ω (n + j)) ∈ A} =
      (1 / 2 : ℝ≥0∞) ^ n * coinMeasure A := by
  classical
  have hC : MeasurableSet {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} := by
    have : {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} = ⋂ j : Fin n, {ω | ω j = u j} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  set C := {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j}
  set ν : Measure (ℕ → Bool) := (coinMeasure.restrict C).map (fun ω j => ω (n + j))
  have hν : ∀ B, MeasurableSet B →
      ν B = coinMeasure {ω | (∀ j : Fin n, ω j = u j) ∧ (fun j => ω (n + j)) ∈ B} := by
    intro B hB
    rw [Measure.map_apply (measurable_shift n) hB, Measure.restrict_apply (measurable_shift n hB)]
    congr 1
    ext ω; simp [C, and_comm]
  have key : (2 ^ n : ℝ≥0∞) • ν = coinMeasure := by
    unfold coinMeasure
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.smul_apply, hν _ (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
    set S : Finset ℕ := Finset.range n ∪ s.map (addLeftEmbedding n)
    set T : ℕ → Set Bool := fun j => if h : j < n then {u ⟨j, h⟩} else t (j - n)
    have hset : {ω : ℕ → Bool | (∀ j : Fin n, ω j = u j) ∧
        (fun j => ω (n + j)) ∈ (s : Set ℕ).pi t} = (S : Set ℕ).pi T := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_union, Finset.coe_range,
        Finset.coe_map, Set.mem_union, Set.mem_Iio, Set.mem_image, Finset.mem_coe, S, T]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases hj with hj | ⟨i, hi, rfl⟩
        · rw [dif_pos hj]; exact h1 ⟨j, hj⟩
        · have : ¬ (addLeftEmbedding n i < n) := by simp [addLeftEmbedding]
          rw [dif_neg this]
          show ω (n + i) ∈ t (n + i - n)
          rw [Nat.add_sub_cancel_left]; exact h2 i hi
      · intro h
        refine ⟨fun j => ?_, fun i hi => ?_⟩
        · have := h j (Or.inl j.2)
          rw [dif_pos j.2] at this
          simpa using this
        · have := h (n + i) (Or.inr ⟨i, hi, by simp [addLeftEmbedding]⟩)
          rw [dif_neg (by omega), Nat.add_sub_cancel_left] at this
          exact this
    rw [hset, smul_eq_mul]
    unfold coinMeasure
    rw [Measure.infinitePi_pi]
    · have hdisj : Disjoint (Finset.range n) (s.map (addLeftEmbedding n)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp [addLeftEmbedding] at ha hb
        omega
      rw [Finset.prod_union hdisj, Finset.prod_map]
      have h1 : ∏ x ∈ Finset.range n, fairBit (T x) = (1 / 2 : ℝ≥0∞) ^ n := by
        rw [← Finset.card_range n, ← Finset.prod_const]
        refine Finset.prod_congr (by simp) fun j hj => ?_
        have hj' : j < n := Finset.mem_range.1 hj
        simp only [T, dif_pos hj', fairBit_singleton]
      have h2 : ∏ x ∈ s, fairBit (T (addLeftEmbedding n x)) = ∏ x ∈ s, fairBit (t x) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [T, addLeftEmbedding_apply, dif_neg (show ¬ (n + i < n) by omega)]
        rw [show n + i - n = i by omega]
      rw [h1, h2, ← mul_assoc, ← mul_pow, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    · intro j _
      by_cases h : j < n
      · simp only [T, dif_pos h]; exact measurableSet_singleton _
      · simp only [T, dif_neg h]; exact ht _
  have := congrArg (fun m : Measure (ℕ → Bool) => m A) key
  simp only [Measure.smul_apply, smul_eq_mul] at this
  rw [← hν A hA, ← this, ← mul_assoc, ← mul_pow]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]


lemma cyl_measure (n : ℕ) (u : Fin n → Bool) :
    coinMeasure {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} = (1 / 2 : ℝ≥0∞) ^ n := by
  have := cyl_shift n u Set.univ MeasurableSet.univ
  have hu : coinMeasure Set.univ = 1 := by unfold coinMeasure; exact measure_univ
  simp only [Set.mem_univ, and_true, hu, mul_one] at this
  exact this

lemma cyl_measurable (n : ℕ) (u : Fin n → Bool) :
    MeasurableSet {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} := by
  have : {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} = ⋂ j : Fin n, {ω | ω j = u j} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

end F2Core

theorem solution (ω : ℕ → Bool) (n : ℕ) :
    coinMeasure {ω' | ∀ j, j < n → ω' j = ω j} = (1 / 2 : ℝ≥0∞) ^ n := by
  have : {ω' : ℕ → Bool | ∀ j, j < n → ω' j = ω j} =
      {ω' : ℕ → Bool | ∀ j : Fin n, ω' j = (fun j : Fin n => ω j) j} := by
    ext ω'; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩
  rw [this, F2Core.cyl_measure]
