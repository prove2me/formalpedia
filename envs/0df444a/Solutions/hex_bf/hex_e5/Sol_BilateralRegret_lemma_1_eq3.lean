-- Prove2me | solution 1 for BilateralRegret.lemma_1_eq3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:24:23.240736+00:00
-- url     : https://prove2.me/submissions/3e83f8d0-d912-4d77-b1e6-c8f30cb03193

import Mathlib
import Definitions.hex_34.hex_b9.Def_BilateralRegret_GFT

open MeasureTheory ProbabilityTheory

namespace BilateralRegretLemma1Eq3

open BilateralRegret

lemma slice1 (s b p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    unif.real {u | s ≤ p ∧ p ≤ u ∧ u ≤ b} = if s ≤ p then max (b - p) 0 else 0 := by
  by_cases hs : s ≤ p
  · have : {u : ℝ | s ≤ p ∧ p ≤ u ∧ u ≤ b} = Set.Icc p b := by ext u; simp [hs]
    rw [this, measureReal_def, unif, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc hp.1 hb.2), Real.volume_Icc,
      ENNReal.toReal_ofReal', if_pos hs]
  · simp [hs]

lemma slice2 (s b p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unif.real {u | s ≤ u ∧ u ≤ p ∧ p ≤ b} = if p ≤ b then max (p - s) 0 else 0 := by
  by_cases hb : p ≤ b
  · have : {u : ℝ | s ≤ u ∧ u ≤ p ∧ p ≤ b} = Set.Icc s p := by
      ext u; simp [hb]
    rw [this, measureReal_def, unif, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc hs.1 hp.2), Real.volume_Icc,
      ENNReal.toReal_ofReal', if_pos hb]
  · simp [hb]

end BilateralRegretLemma1Eq3

open BilateralRegret BilateralRegretLemma1Eq3 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B U : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B) (hUm : Measurable U)
    (hS : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Set.Icc (0 : ℝ) 1)
    (hU : P.map U = unif) (hind : IndepFun U (fun ω => (S ω, B ω)) P)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, GFT p (S ω) (B ω) ∂P =
      P.real {ω | S ω ≤ p ∧ p ≤ U ω ∧ U ω ≤ B ω} + P.real {ω | S ω ≤ U ω ∧ U ω ≤ p ∧ p ≤ B ω} := by
  set W : Ω → ℝ × ℝ := fun ω => (S ω, B ω) with hW
  have hWm : Measurable W := hSm.prodMk hBm
  have : IsProbabilityMeasure unif := hU ▸ Measure.isProbabilityMeasure_map hUm.aemeasurable
  have hmap : P.map (fun ω => (U ω, W ω)) = unif.prod (P.map W) := by
    rw [← hU]
    exact (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hWm.aemeasurable).1 hind
  have key : ∀ A : Set (ℝ × (ℝ × ℝ)), MeasurableSet A →
      P.real {ω | (U ω, W ω) ∈ A} = ∫ ω, unif.real ((fun u => (u, W ω)) ⁻¹' A) ∂P := by
    intro A hA
    have hm := measurable_measure_prodMk_right (μ := unif) hA
    have h1 : P {ω | (U ω, W ω) ∈ A} = ∫⁻ ω, unif ((fun u => (u, W ω)) ⁻¹' A) ∂P := by
      have : {ω | (U ω, W ω) ∈ A} = (fun ω => (U ω, W ω)) ⁻¹' A := rfl
      rw [this, ← Measure.map_apply (hUm.prodMk hWm) hA, hmap, Measure.prod_apply_symm hA,
        lintegral_map hm hWm]
    simp only [measureReal_def]
    rw [h1, integral_toReal (μ := P) (f := fun ω => unif ((fun u => (u, W ω)) ⁻¹' A))
      (hm.comp hWm).aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)]
  have hint : ∀ A : Set (ℝ × (ℝ × ℝ)), MeasurableSet A →
      Integrable (fun ω => unif.real ((fun u => (u, W ω)) ⁻¹' A)) P := by
    intro A hA
    refine Integrable.of_bound (C := 1)
      ((measurable_measure_prodMk_right (μ := unif) hA).comp hWm).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hA1 : MeasurableSet {x : ℝ × (ℝ × ℝ) | x.2.1 ≤ p ∧ p ≤ x.1 ∧ x.1 ≤ x.2.2} := by
    measurability
  have hA2 : MeasurableSet {x : ℝ × (ℝ × ℝ) | x.2.1 ≤ x.1 ∧ x.1 ≤ p ∧ p ≤ x.2.2} := by
    measurability
  have e1 := key _ hA1
  have e2 := key _ hA2
  simp only [Set.mem_ofPred_eq, hW] at e1 e2
  rw [e1, e2, ← integral_add (hint _ hA1) (hint _ hA2)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Set.preimage_ofPred_eq, hW]
  rw [slice1 _ _ _ hp (hB ω), slice2 _ _ _ hp (hS ω)]
  simp only [GFT, ind]
  by_cases h1 : S ω ≤ p <;> by_cases h2 : p ≤ B ω <;> simp only [h1, h2, and_self, and_true,
    and_false, if_true, if_false, mul_zero, mul_one, zero_add, add_zero]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · exact (max_eq_right (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm
