-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_candidate_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:27:20.307302+00:00
-- url     : https://prove2.me/submissions/b6327881-88c4-4c11-bc5d-86f278c0f95a

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal Interval
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (S K : ℝ)
    (hN : ∀ t < 0, v t=S+K*t)
    (hC : ContinuousOn v (Ici 0)) (hC1 : ContDiffOn ℝ 1 v (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative v) :
    Measurable v ∧ (∀ a b, IntervalIntegrable v volume a b) ∧
    (∀ x > 0, DifferentiableAt ℝ v x) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ L : ℝ≥0, LipschitzOnWith L (deriv v) (Icc a b)) ∧
    ∀ b ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ≤ b, |v t| ≤ C+|K| * |t| := by
  let f := fun t => S+K*t
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hv : Measurable v := by
    have H' : Measurable (piecewise (Ici (0 : ℝ)) v f) := hC.measurable_piecewise hf.continuousOn measurableSet_Ici
    convert H' using 1
    funext y
    by_cases hy : 0 ≤ y
    · simp [hy,Set.piecewise]
    · simp [hy,Set.piecewise,hN y (lt_of_not_ge hy),f]
  have hB (b : ℝ) (hb : 0 ≤ b) : ∃ C ≥ (0 : ℝ), ∀ t ≤ b, |v t| ≤ C+|K| * |t| := by
    obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image
      (hC.abs.mono (show Icc (0 : ℝ) b ⊆ Ici 0 from Icc_subset_Ici_self))
    let C := max A |S|
    refine ⟨C,(abs_nonneg _).trans (le_max_right _ _),?_⟩
    intro t ht
    by_cases hn : t < 0
    · rw [hN t hn]
      exact (abs_add_le S (K*t)).trans (by
        rw [abs_mul]
        exact add_le_add_left (le_max_right A |S|) _)
    · exact ((hA ⟨t,⟨le_of_not_gt hn,ht⟩,rfl⟩).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine ⟨hv,?_,?_,?_,hB⟩
  · intro a b
    obtain ⟨C,hC0,hb⟩ := hB (max 0 (max a b)) (le_max_left _ _)
    have hF : IntervalIntegrable (fun t => C+|K| * |t|) volume a b :=
      (show Continuous (fun t : ℝ => C+|K| * |t|) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegrable_iff] at hF ⊢
    refine hF.mono' hv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with t ht
    rw [Real.norm_eq_abs]
    exact hb t (ht.2.trans (le_max_right _ _))
  · intro x hx
    exact (hC1.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  · intro a b ha hab
    obtain ⟨C,hC0,H⟩ := hLip a b ha hab
    let L : ℝ≥0 := ⟨C,hC0⟩
    refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    change |deriv v x-deriv v y| ≤ C * |x-y|
    exact H x hx y hy
