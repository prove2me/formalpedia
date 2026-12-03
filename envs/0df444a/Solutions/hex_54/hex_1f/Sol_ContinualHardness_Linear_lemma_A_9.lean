-- Prove2me | solution 1 for ContinualHardness.Linear.lemma_A_9
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:00.874649+00:00
-- url     : https://prove2.me/submissions/62749b18-5c42-45aa-804a-3d892ff5c55d

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

set_option autoImplicit false

theorem solution (M N q : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (πu πv : Fin M → Fin N)
    (hqu : ∀ i : Fin N, (Finset.univ.filter fun j => πu j = i).card ≤ q)
    (hqv : ∀ i : Fin N, (Finset.univ.filter fun j => πv j = i).card ≤ q)
    (a b : Fin M → ℝ)
    (hfold : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j => πu j = i), a j =
        ∑ j ∈ Finset.univ.filter (fun j => πv j = i), b j)
    (hgood_u : ∃ j, τ * Real.sqrt (∑ k, a k ^ 2) < |a j|)
    (hgood_v : ∃ j, τ * Real.sqrt (∑ k, b k ^ 2) < |b j|)
    (hnice_u : Set.InjOn πu
      ({j | τ / 4 * Real.sqrt (∑ k, a k ^ 2) < |a j|} ∪
        {j | ¬ (τ / 4 * Real.sqrt (∑ k, a k ^ 2) < |a j|) ∧
          τ / (4 * q) * Real.sqrt (∑ k, a k ^ 2) < |a j|}))
    (hnice_v : Set.InjOn πv
      ({j | τ / 4 * Real.sqrt (∑ k, b k ^ 2) < |b j|} ∪
        {j | ¬ (τ / 4 * Real.sqrt (∑ k, b k ^ 2) < |b j|) ∧
          τ / (4 * q) * Real.sqrt (∑ k, b k ^ 2) < |b j|})) :
    ∃ i : Fin N,
      (∃ j, τ / 4 * Real.sqrt (∑ k, b k ^ 2) < |b j| ∧ πv j = i) ∧
      (∃ j, τ / 4 * Real.sqrt (∑ k, a k ^ 2) < |a j| ∧ πu j = i) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hgood_u
  have hqpos : 0 < q :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨j₀, by simp⟩) (hqu (πu j₀))
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqr1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  have sum_bound (s : Finset (Fin M)) (f : Fin M → ℝ) (C D : ℝ)
      (hC : 0 ≤ C) (hD : 0 ≤ D)
      (hbig : ∀ i ∈ s, |f i| ≤ C)
      (hone : ∀ i ∈ s, ∀ j ∈ s, D < |f i| → D < |f j| → i = j) :
      |∑ i ∈ s, f i| ≤ C + (s.card : ℝ) * D := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    by_cases hex : ∃ i ∈ s, D < |f i|
    · obtain ⟨i, hi, hfi⟩ := hex
      have hsmall : ∀ j ∈ s.erase i, |f j| ≤ D := by
        intro j hj
        by_contra h
        exact (Finset.mem_erase.mp hj).1
          (hone j (Finset.mem_erase.mp hj).2 i hi (lt_of_not_ge h) hfi)
      have hrest : (∑ j ∈ s.erase i, |f j|) ≤ ((s.erase i).card : ℝ) * D := by
        calc
          _ ≤ ∑ j ∈ s.erase i, D := Finset.sum_le_sum hsmall
          _ = _ := by simp
      have hcard : ((s.erase i).card : ℝ) ≤ (s.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset i s)
      have hprod := mul_le_mul_of_nonneg_right hcard hD
      have heq := Finset.sum_erase_add (s := s) (fun j => |f j|) hi
      linarith [hbig i hi]
    · have hsmall : ∀ i ∈ s, |f i| ≤ D := by
        intro i hi
        by_contra h
        exact hex ⟨i, hi, lt_of_not_ge h⟩
      calc
        _ ≤ ∑ i ∈ s, D := Finset.sum_le_sum hsmall
        _ = (s.card : ℝ) * D := by simp
        _ ≤ C + (s.card : ℝ) * D := by linarith
  have core (π π' : Fin M → Fin N) (v v' : Fin M → ℝ) (A B : ℝ)
      (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A)
      (hv : ∃ j, 4 * A < |v j|)
      (hcard : ∀ i : Fin N, (Finset.univ.filter fun j => π j = i).card ≤ q)
      (hcard' : ∀ i : Fin N, (Finset.univ.filter fun j => π' j = i).card ≤ q)
      (hinj : Set.InjOn π {j | A / (q : ℝ) < |v j|})
      (hinj' : Set.InjOn π' {j | B / (q : ℝ) < |v' j|})
      (hfold' : ∀ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j => π j = i), v j =
          ∑ j ∈ Finset.univ.filter (fun j => π' j = i), v' j) :
      ∃ i : Fin N, (∃ j, B < |v' j| ∧ π' j = i) ∧
        (∃ j, A < |v j| ∧ π j = i) := by
    obtain ⟨j, hj⟩ := hv
    have hjA : A < |v j| := by linarith
    have hdivA : A / (q : ℝ) ≤ A := (div_le_iff₀ hqr).mpr (by nlinarith)
    have hjmem : A / (q : ℝ) < |v j| := hdivA.trans_lt hjA
    let i := π j
    let s := Finset.univ.filter fun k => π k = i
    let t := Finset.univ.filter fun k => π' k = i
    have hjs : j ∈ s := by simp [s, i]
    by_contra hnot
    have hbsmall : ∀ k ∈ t, |v' k| ≤ B := by
      intro k hk
      by_contra h
      apply hnot
      exact ⟨i, ⟨k, lt_of_not_ge h, (Finset.mem_filter.mp hk).2⟩,
        ⟨j, hjA, rfl⟩⟩
    have hone : ∀ k ∈ t, ∀ l ∈ t,
        B / (q : ℝ) < |v' k| → B / (q : ℝ) < |v' l| → k = l := by
      intro k hk l hl hkl hll
      apply hinj' hkl hll
      exact (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
    have hsumt := sum_bound t v' B (B / (q : ℝ)) hB (div_nonneg hB hqr.le) hbsmall hone
    have htc : (t.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard' i
    have htp := mul_le_mul_of_nonneg_right htc (div_nonneg hB hqr.le)
    have hqB : (q : ℝ) * (B / (q : ℝ)) = B := by field_simp
    have hsumt2 : |∑ k ∈ t, v' k| ≤ 2 * B := by linarith
    have hsmall : ∀ k ∈ s.erase j, |v k| ≤ A / (q : ℝ) := by
      intro k hk
      by_contra h
      have heq : π k = π j := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
      exact (Finset.mem_erase.mp hk).1 (hinj (lt_of_not_ge h) hjmem heq)
    have hrest : |∑ k ∈ s.erase j, v k| ≤ A := by
      have hsc : ((s.erase j).card : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset j s)).trans (hcard i)
      calc
        _ ≤ ∑ k ∈ s.erase j, |v k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ s.erase j, A / (q : ℝ) := Finset.sum_le_sum hsmall
        _ = ((s.erase j).card : ℝ) * (A / (q : ℝ)) := by simp
        _ ≤ (q : ℝ) * (A / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hsc (div_nonneg hA hqr.le)
        _ = A := by field_simp
    have heq : (∑ k ∈ s.erase j, v k) + v j = ∑ k ∈ s, v k :=
      Finset.sum_erase_add (s := s) v hjs
    have hjbound : |v j| ≤ |∑ k ∈ s, v k| + |∑ k ∈ s.erase j, v k| := by
      calc
        _ = |(∑ k ∈ s, v k) - (∑ k ∈ s.erase j, v k)| := by rw [← heq]; ring_nf
        _ ≤ _ := abs_sub _ _
    have hfib : (∑ k ∈ s, v k) = ∑ k ∈ t, v' k := hfold' i
    rw [hfib] at hjbound
    linarith
  let A : ℝ := τ / 4 * Real.sqrt (∑ k, a k ^ 2)
  let B : ℝ := τ / 4 * Real.sqrt (∑ k, b k ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAu : A / (q : ℝ) = τ / (4 * q) * Real.sqrt (∑ k, a k ^ 2) := by
    dsimp [A]
    field_simp
  have hBv : B / (q : ℝ) = τ / (4 * q) * Real.sqrt (∑ k, b k ^ 2) := by
    dsimp [B]
    field_simp
  have hiA : Set.InjOn πu {j | A / (q : ℝ) < |a j|} := by
    intro j hj k hk heq
    apply hnice_u (x₁ := j) (x₂ := k) _ _ heq
    · by_cases h : τ / 4 * Real.sqrt (∑ k, a k ^ 2) < |a j|
      · exact Or.inl h
      · exact Or.inr ⟨h, by simpa only [Set.mem_setOf_eq, ← hAu] using hj⟩
    · by_cases h : τ / 4 * Real.sqrt (∑ k, a k ^ 2) < |a k|
      · exact Or.inl h
      · exact Or.inr ⟨h, by simpa only [Set.mem_setOf_eq, ← hAu] using hk⟩
  have hiB : Set.InjOn πv {j | B / (q : ℝ) < |b j|} := by
    intro j hj k hk heq
    apply hnice_v (x₁ := j) (x₂ := k) _ _ heq
    · by_cases h : τ / 4 * Real.sqrt (∑ k, b k ^ 2) < |b j|
      · exact Or.inl h
      · exact Or.inr ⟨h, by simpa only [Set.mem_setOf_eq, ← hBv] using hj⟩
    · by_cases h : τ / 4 * Real.sqrt (∑ k, b k ^ 2) < |b k|
      · exact Or.inl h
      · exact Or.inr ⟨h, by simpa only [Set.mem_setOf_eq, ← hBv] using hk⟩
  have hga : ∃ j, 4 * A < |a j| := by
    refine ⟨j₀, ?_⟩
    dsimp [A]
    nlinarith [hj₀]
  have hgb : ∃ j, 4 * B < |b j| := by
    obtain ⟨j, hj⟩ := hgood_v
    refine ⟨j, ?_⟩
    dsimp [B]
    nlinarith [hj]
  rcases le_total B A with hBA | hAB
  · exact core πu πv a b A B hA hB hBA hga hqu hqv hiA hiB hfold
  · obtain ⟨i, ha, hb⟩ := core πv πu b a B A hB hA hAB hgb hqv hqu hiB hiA
      (fun i => (hfold i).symm)
    exact ⟨i, hb, ha⟩
