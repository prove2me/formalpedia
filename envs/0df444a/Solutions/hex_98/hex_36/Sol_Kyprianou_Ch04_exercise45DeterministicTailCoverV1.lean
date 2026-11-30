-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45DeterministicTailCoverV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:35:25.778725+00:00
-- url     : https://prove2.me/submissions/20eae80c-26d4-4c69-897f-258cc759d397

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Use the triangle inequality to select one cutoff relative to the upper cutoff. Approximate it from the right and then approximate physical time from the right, losing at most a quarter of the original tolerance. -/
theorem solution
    (A : ℝ → NNReal → ℝ) (b δ : ℝ) (T : NNReal) (hδ : 0 < δ)
    (r : ℕ → ℝ) (s : ℕ → NNReal)
    (hr : ∀ a : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
      ∃ i, a ≤ r i ∧ dist (r i) a < ε)
    (hs : ∀ t ≤ T, ∀ ε : ℝ, 0 < ε →
      ∃ j, t ≤ s j ∧ dist (s j) t < ε)
    (hc : ∀ a : ℝ, 0 < a → a < b → ∀ t ≤ T,
      ContinuousWithinAt (fun e => A e t) (Ici a) a)
    (ht : ∀ i t, t ≤ T →
      ContinuousWithinAt (fun u => A (r i) u - A b u) (Ici t) t) :
    (∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
      ∃ t ≤ T, δ ≤ |A a t-A q t|) →
      ∃ i j : ℕ, δ/4 ≤ |A (r i) (s j)-A b (s j)| := by
  rintro ⟨a,q,ha,hab,hq,hqb,t,hT,hd⟩
  have hbig : ∃ e : ℝ, 0 < e ∧ e < b ∧ δ/2 ≤ |A e t-A b t| := by
    by_cases h : δ/2 ≤ |A a t-A b t|
    · exact ⟨a,ha,hab,h⟩
    · refine ⟨q,hq,hqb,?_⟩
      have htri := abs_sub_le (A a t) (A b t) (A q t)
      rw [abs_sub_comm (A b t) (A q t)] at htri
      linarith
  obtain ⟨e,he,heb,hlarge⟩ := hbig
  obtain ⟨ε,hε,hε'⟩ := Metric.continuousWithinAt_iff.mp (hc e he heb t hT)
    (δ/8) (by positivity)
  obtain ⟨i,hi,hir⟩ := hr e he heb ε hε
  have h1 : |A (r i) t-A e t| < δ/8 := by
    simpa only [Real.dist_eq] using hε' hi hir
  have h2 : δ*3/8 ≤ |A (r i) t-A b t| := by
    have hh := abs_sub_le (A e t) (A (r i) t) (A b t)
    rw [abs_sub_comm (A e t) (A (r i) t)] at hh
    linarith
  obtain ⟨η,hη,hη'⟩ := Metric.continuousWithinAt_iff.mp (ht i t hT)
    (δ/8) (by positivity)
  obtain ⟨j,hj,hjs⟩ := hs t hT η hη
  have h3 : |(A (r i) (s j)-A b (s j))-(A (r i) t-A b t)| < δ/8 := by
    simpa only [Real.dist_eq] using hη' hj hjs
  refine ⟨i,j,?_⟩
  have h4 := abs_sub_le (A (r i) t-A b t) (A (r i) (s j)-A b (s j)) 0
  rw [abs_sub_comm (A (r i) t-A b t) (A (r i) (s j)-A b (s j)),
    sub_zero,sub_zero] at h4
  linarith
