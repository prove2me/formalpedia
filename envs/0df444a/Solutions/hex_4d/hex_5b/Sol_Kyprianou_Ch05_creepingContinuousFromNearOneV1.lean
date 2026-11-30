-- Prove2me | solution 1 for Kyprianou.Ch05.creepingContinuousFromNearOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:08:54.635719+00:00
-- url     : https://prove2.me/submissions/9dd9a727-b986-4594-963e-f15818713a1b

import Theorems.hex_c3.hex_92.Thm_Kyprianou_Ch05_creepingIncrementBoundV1
import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The accepted increment inequality controls both sides of each point by the probability at the absolute spatial gap. Treat zero using p(0)=1 and conclude by the metric continuity criterion. -/
theorem solution
    (p : ℝ → ℝ) (hZero : p 0 = 1)
    (hBound : ∀ t : ℝ, 0 ≤ t → 0 ≤ p t ∧ p t ≤ 1)
    (hMarkov : ∀ a b : ℝ, 0 < a → 0 < b →
      p a * p b ≤ p (a+b) ∧ p (a+b) ≤ p a * p b + 1 - p b)
    (hLim : Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)) :
    ContinuousOn p (Ici (0 : ℝ)) := by
  have hinc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      |p (a+b) - p a| ≤ 1-p b := by
    rcases eq_or_lt_of_le ha with he | hap
    · rw [← he,zero_add,hZero,abs_of_nonpos (sub_nonpos.mpr (hBound b hb).2)]
      linarith
    rcases eq_or_lt_of_le hb with he | hbp
    · rw [← he,add_zero,hZero,sub_self,abs_zero,sub_self]
    exact Kyprianou.Ch05.creepingIncrementBoundV1 (p a) (p b) (p (a+b))
      (hBound a ha).1 (hBound a ha).2 (hBound b hb).2
      (hMarkov a b hap hbp).1 (hMarkov a b hap hbp).2
  have hmod (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      |p b-p a| ≤ 1-p (b-a) := by
    have h := hinc a (b-a) ha (sub_nonneg.mpr hab)
    have he : a+(b-a)=b := by ring
    rwa [he] at h
  apply Metric.continuousOn_iff.mpr
  intro b hb ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLim ε hε
  refine ⟨δ,hδ,?_⟩
  intro a ha hab
  rcases lt_trichotomy a b with h | h | h
  · have hd : 0 < b-a := sub_pos.mpr h
    have hdδ : dist (b-a) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hd]
      rwa [dist_comm,Real.dist_eq,abs_of_pos hd] at hab
    have hlim := hclose (show b-a ∈ Ioi (0 : ℝ) from hd) hdδ
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hBound (b-a) hd.le).2)] at hlim
    rw [Real.dist_eq,abs_sub_comm]
    exact lt_of_le_of_lt (hmod a b ha h.le) (by linarith)
  · rw [h,dist_self]
    exact hε
  · have hd : 0 < a-b := sub_pos.mpr h
    have hdδ : dist (a-b) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hd]
      rwa [Real.dist_eq,abs_of_pos hd] at hab
    have hlim := hclose (show a-b ∈ Ioi (0 : ℝ) from hd) hdδ
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hBound (a-b) hd.le).2)] at hlim
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hmod b a hb h.le) (by linarith)

