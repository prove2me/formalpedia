-- Prove2me | solution 1 for MultiItemRev.Decomp.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T04:21:54.339265+00:00
-- url     : https://prove2.me/submissions/5e9313f3-068a-424f-b3ef-5de813186921

import Mathlib
import Definitions.hex_d1.hex_73.Def_MultiItemRev_Decomp_Model

open MeasureTheory
open scoped NNReal ENNReal

open MultiItemRev.Decomp

theorem posted_price_le_aux (ν : Measure ℝ≥0) (z : ℝ≥0) :
    (z : ℝ≥0∞) * ν {y | z ≤ y} ≤ Rev1 ν := by
  let M : Mechanism Unit :=
    { q := fun x _ => if z ≤ x () then 1 else 0
      s := fun x => if z ≤ x () then (z : ℝ) else 0 }
  have hadm : IsAdmissible M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x i; simp only [M]; split_ifs <;> simp
    · intro x x'
      simp only [buyerPayoff, M, Finset.univ_unique, Finset.sum_singleton]
      by_cases h1 : z ≤ x' ()
      · by_cases h2 : z ≤ x ()
        · simp [h1, h2]
        · have : (x () : ℝ) < z := by exact_mod_cast not_le.mp h2
          simp [h1, h2]; linarith
      · by_cases h2 : z ≤ x ()
        · have : (z : ℝ) ≤ x () := by exact_mod_cast h2
          simp [h1, h2]
        · simp [h1, h2]
    · intro x
      simp only [buyerPayoff, M, Finset.univ_unique, Finset.sum_singleton]
      by_cases h2 : z ≤ x ()
      · have : (z : ℝ) ≤ x () := by exact_mod_cast h2
        simp [h2]
      · simp [h2]
    · show Measurable fun x : Unit → ℝ≥0 => if z ≤ x () then (z : ℝ) else 0
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_le measurable_const (measurable_pi_apply ())
  have hle := le_iSup₂ (f := fun (M : Mechanism Unit) (_ : IsAdmissible M) =>
    (expRevenue (oneGood ν) M).toENNReal) M hadm
  refine le_trans ?_ hle
  have hs : ∀ t : ℝ≥0, M.s (fun _ => t) = if z ≤ t then (z : ℝ) else 0 := fun t => rfl
  have hmeas : Measurable (fun x : Unit → ℝ≥0 => ENNReal.ofReal (M.s x)) := by
    have : Measurable M.s := hadm.2.2.2
    exact ENNReal.measurable_ofReal.comp this
  have hm : Measurable (fun t : ℝ≥0 => (fun _ : Unit => t)) := measurable_pi_lambda _ (fun _ => measurable_id)
  have e1 : ∫⁻ x, ENNReal.ofReal (M.s x) ∂(oneGood ν) = (z : ℝ≥0∞) * ν {y | z ≤ y} := by
    rw [oneGood, lintegral_map hmeas hm]
    have : (fun t : ℝ≥0 => ENNReal.ofReal (M.s (fun _ => t))) = Set.indicator {y | z ≤ y} (fun _ => (z : ℝ≥0∞)) := by
      ext t; simp only [hs, Set.indicator, Set.mem_setOf_eq]
      split_ifs <;> simp
    have hS : MeasurableSet {y : ℝ≥0 | z ≤ y} := measurableSet_le measurable_const measurable_id
    rw [this, lintegral_indicator hS, setLIntegral_const]
  have e2 : ∫⁻ x, ENNReal.ofReal (-M.s x) ∂(oneGood ν) = 0 := by
    have : ∀ x, ENNReal.ofReal (-M.s x) = 0 := by
      intro x; simp only [M]; split_ifs <;> simp
    simp [this]
  simp only [expRevenue, e1, e2]
  have : ((z : ℝ≥0∞) * ν {y | z ≤ y} : ℝ≥0∞) = (((z : ℝ≥0∞) * ν {y | z ≤ y} : ℝ≥0∞) : EReal).toENNReal := by
    rw [EReal.toENNReal_coe]
  refine le_trans (le_of_eq this) ?_
  simp

theorem solution (νY νZ : Measure ℝ≥0) [IsProbabilityMeasure νY] [IsProbabilityMeasure νZ] :
    ∫⁻ yz, (if yz.2 ≤ yz.1 then (yz.2 : ℝ≥0∞) else 0) ∂(νY.prod νZ) ≤ Rev1 νY := by
  have hmeas : Measurable (fun yz : ℝ≥0 × ℝ≥0 => if yz.2 ≤ yz.1 then (yz.2 : ℝ≥0∞) else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_snd measurable_fst
    · exact measurable_coe_nnreal_ennreal.comp measurable_snd
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  calc ∫⁻ z, ∫⁻ y, (if z ≤ y then (z : ℝ≥0∞) else 0) ∂νY ∂νZ
      ≤ ∫⁻ z, Rev1 νY ∂νZ := by
        refine lintegral_mono fun z => ?_
        have : (fun y : ℝ≥0 => if z ≤ y then (z : ℝ≥0∞) else 0) = Set.indicator {y | z ≤ y} (fun _ => (z : ℝ≥0∞)) := by
          ext y; simp [Set.indicator]
        have hS : MeasurableSet {y : ℝ≥0 | z ≤ y} := measurableSet_le measurable_const measurable_id
        rw [this, lintegral_indicator hS, setLIntegral_const]
        exact posted_price_le_aux νY z
    _ = Rev1 νY := by simp

