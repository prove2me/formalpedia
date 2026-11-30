-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_bound_empirical_measurable_suprema
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:32.967443+00:00
-- url     : https://prove2.me/submissions/14f0fd5b-4d9e-4f5e-9196-066f7e1df674

import Theorems.hex_90.hex_3a.Thm_FoundationsML_MultiClass_rademacher_bound_measurable_suprema
import Theorems.hex_da.hex_f9.Thm_FoundationsML_MultiClass_rademacher_le_empirical_whp

open MeasureTheory FoundationsML.MultiClass

theorem solution {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (hGm : ∀ g ∈ G, Measurable g)
    (m : ℕ) (hm : 0 < m)
    (hΦ : Measurable (fun S : Fin m → Z =>
      sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G)))
    (hghost : Measurable (fun W : (Fin m → Z) × (Fin m → Z) =>
      sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → Z =>
      sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → Z | ∀ g ∈ G, (∫ z, g z ∂D) ≤ (1 / (m : ℝ)) * ∑ i, g (S i) +
        2 * EmpiricalRademacherComplexity G S + 3 * Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  rcases G.eq_empty_or_nonempty with hGe | ⟨g0, hg0⟩
  · have : {S : Fin m → Z | ∀ g ∈ G, (∫ z, g z ∂D) ≤ (1 / (m : ℝ)) * ∑ i, g (S i) +
        2 * EmpiricalRademacherComplexity G S + 3 * Real.sqrt (Real.log (2 / δ) / (2 * m))} =
        Set.univ := by
      ext S; simp [hGe]
    rw [this, measure_univ]; simp; linarith
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ21 : δ / 2 < 1 := by linarith
  have hlog : Real.log (1 / (δ / 2)) = Real.log (2 / δ) := by congr 1; field_simp
  set t := Real.sqrt (Real.log (2 / δ) / (2 * m)) with ht
  set R := RademacherComplexity D G m with hRdef
  have hRm : Measurable (fun S : Fin m → Z => EmpiricalRademacherComplexity G S) := by
    unfold EmpiricalRademacherComplexity
    exact (Finset.measurable_sum _ fun σ _ => hrad σ).const_mul _
  -- event A from Theorem 3.3 (3.3)
  set A := {S : Fin m → Z | ∀ g ∈ G, (∫ z, g z ∂D) ≤ (1 / (m : ℝ)) * ∑ i, g (S i) +
        2 * R + t} with hA
  have hAeq : A = {S : Fin m → Z | sSup ((fun g : Z → ℝ =>
      (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G) ≤ 2 * R + t} := by
    ext S
    simp only [hA, Set.mem_setOf_eq]
    have hbdd : BddAbove ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hint : (∫ z, g z ∂D) ≤ 1 := by
        calc (∫ z, g z ∂D) ≤ ∫ _z, (1 : ℝ) ∂D :=
              integral_mono (Integrable.of_mem_Icc 0 1 (hGm g hg).aemeasurable
                (ae_of_all _ (hGb g hg))) (integrable_const _) fun z => (hGb g hg z).2
          _ = 1 := by simp
      have : 0 ≤ (1 / (m : ℝ)) * ∑ i, g (S i) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hGb g hg _).1)
      linarith
    rw [csSup_le_iff hbdd ⟨_, g0, hg0, rfl⟩]
    constructor
    · rintro h _ ⟨g, hg, rfl⟩
      have := h g hg; linarith
    · intro h g hg
      have := h _ ⟨g, hg, rfl⟩; simp only at this; linarith
  have hAm : MeasurableSet A := by
    rw [hAeq]; exact measurableSet_le hΦ measurable_const
  have hAμ : 1 - δ / 2 ≤ (μ A).toReal := by
    have := rademacher_bound_measurable_suprema D G hGb hGm m hm hΦ hghost hrad (δ / 2) hδ2 hδ21
    rw [hlog] at this
    exact this
  -- event B from (3.14)
  set B := {S : Fin m → Z | R ≤ EmpiricalRademacherComplexity G S + t} with hB
  have hBm : MeasurableSet B := measurableSet_le measurable_const (hRm.add measurable_const)
  have hBμ : 1 - δ / 2 ≤ (μ B).toReal := by
    have := rademacher_le_empirical_whp D G hGb m hm hRm (δ / 2) hδ2 hδ21
    rw [hlog] at this
    exact this
  -- union bound
  have hcA : (μ Aᶜ).toReal ≤ δ / 2 := by
    have h1 : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hAm, measure_univ]
    have h2 : (μ A).toReal + (μ Aᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]; simp
    linarith
  have hcB : (μ Bᶜ).toReal ≤ δ / 2 := by
    have h1 : μ B + μ Bᶜ = 1 := by rw [measure_add_measure_compl hBm, measure_univ]
    have h2 : (μ B).toReal + (μ Bᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]; simp
    linarith
  have hABm : MeasurableSet (A ∩ B) := hAm.inter hBm
  have hcAB : (μ (A ∩ B)ᶜ).toReal ≤ δ := by
    rw [Set.compl_inter]
    have := measure_union_le (μ := μ) Aᶜ Bᶜ
    have h3 : (μ (Aᶜ ∪ Bᶜ)).toReal ≤ (μ Aᶜ).toReal + (μ Bᶜ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) this
    linarith
  have hAB : 1 - δ ≤ (μ (A ∩ B)).toReal := by
    have h1 : μ (A ∩ B) + μ (A ∩ B)ᶜ = 1 := by rw [measure_add_measure_compl hABm, measure_univ]
    have h2 : (μ (A ∩ B)).toReal + (μ (A ∩ B)ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]; simp
    linarith
  refine hAB.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  rintro S ⟨hSA, hSB⟩ g hg
  have h1 := hSA g hg
  simp only [hB, Set.mem_setOf_eq] at hSB
  linarith
