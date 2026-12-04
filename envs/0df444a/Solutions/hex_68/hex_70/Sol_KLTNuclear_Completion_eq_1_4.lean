-- Prove2me | solution 1 for KLTNuclear.Completion.eq_1_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:43:50.120575+00:00
-- url     : https://prove2.me/submissions/b0881c09-4cd1-4eab-97eb-5ee81e82c6de

import Mathlib
import Definitions.hex_5d.hex_45.Def_KLTNuclear_Completion_Model

open MatrixCompletion MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n m₁ m₂ : ℕ} (hn : 0 < n) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (I : Fin n → Ω → Fin m₁ × Fin m₂) (hI : ∀ i, KLTNuclear.Completion.UniformIndex P (I i))
    (A : RealMatrix m₁ m₂) :
    KLTNuclear.Completion.l2NormSq P (KLTNuclear.Completion.designMatrix I) A
      = (Real.sqrt ((m₁ : ℝ) * m₂) ^ 2)⁻¹ * frobeniusNormSq A := by
  have hinner : ∀ (j : Fin m₁) (k : Fin m₂), matrixInner A (coordinateMatrix j k) = A j k := by
    intro j k
    simp only [matrixInner, coordinateMatrix, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hpos : (0 : ℝ) < (m₁ : ℝ) * m₂ := by positivity
  have hint : ∀ i, ∫ ω, (matrixInner A (KLTNuclear.Completion.designMatrix I i ω)) ^ 2 ∂P
      = ((m₁ : ℝ) * m₂)⁻¹ * frobeniusNormSq A := by
    intro i
    obtain ⟨hmeas, hunif⟩ := hI i
    have h1 : (fun ω => (matrixInner A (KLTNuclear.Completion.designMatrix I i ω)) ^ 2)
        = fun ω => (fun jk : Fin m₁ × Fin m₂ => A jk.1 jk.2 ^ 2) (I i ω) := by
      funext ω; simp [KLTNuclear.Completion.designMatrix, hinner]
    rw [h1, ← integral_map (f := fun jk : Fin m₁ × Fin m₂ => A jk.1 jk.2 ^ 2) hmeas.aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
      integral_fintype]
    simp only [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton _), hunif,
      smul_eq_mul, frobeniusNormSq, Finset.mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun jk _ => ?_
    simp [ENNReal.toReal_inv]
    exact Integrable.of_finite
  simp only [KLTNuclear.Completion.l2NormSq, hint, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.sq_sqrt hpos.le]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
