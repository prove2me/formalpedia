-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_margin_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:34:45.078052+00:00
-- url     : https://prove2.me/submissions/3eea6d9b-3798-49fe-8b99-8e11f1ff3346

import Theorems.hex_41.hex_88.Thm_FoundationsML_MultiClass_margin_bound_multiclass_continuous_param
import Theorems.hex_50.hex_be.Thm_FoundationsML_MultiClass_empirical_margin_loss_le_exp_objective

open MeasureTheory FoundationsML.MultiClass

theorem solution
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f)
    (N : ℕ) (h : Fin N → X × Fin k → ℝ) (hb : ∀ j z, |h j z| ≤ 1)
    (hmeas : ∀ j (y : Fin k), Measurable (fun x => h j (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity
      (Proj1 {g : X × Fin k → ℝ | ∃ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 ∧
        g = fun z => ∑ j, β j * h j z}) S))
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 →
        GeneralizationError D f (fun z => ∑ j, β j * h j z) ≤
          (Real.exp ρ / (m : ℝ)) * ∑ i, ∑ l ∈ Finset.univ.erase (f (S i)),
            Real.exp (-((∑ j, β j * h j (S i, f (S i))) - ∑ j, β j * h j (S i, l))) +
          (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 {g : X × Fin k → ℝ |
            ∃ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 ∧ g = fun z => ∑ j, β j * h j z}) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  set Θ := {β : Fin N → ℝ // ∑ j, |β j| ≤ 1} with hΘ
  set param : Θ → (X × Fin k → ℝ) := fun β => fun z => ∑ j, β.1 j * h j z with hparam
  have hrange : Set.range param = {g : X × Fin k → ℝ | ∃ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 ∧
      g = fun z => ∑ j, β j * h j z} := by
    ext g; constructor
    · rintro ⟨β, rfl⟩; exact ⟨β.1, β.2, rfl⟩
    · rintro ⟨β, hβ, rfl⟩; exact ⟨⟨β, hβ⟩, rfl⟩
  have hcont : ∀ z : X × Fin k, Continuous (fun β : Θ => param β z) := by
    intro z
    simp only [hparam]
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).mul continuous_const
  have hHb : ∃ M : ℝ, ∀ β : Θ, ∀ z : X × Fin k, |param β z| ≤ M := by
    refine ⟨1, fun β z => ?_⟩
    simp only [hparam]
    calc |∑ j, β.1 j * h j z| ≤ ∑ j, |β.1 j * h j z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |β.1 j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb j z)
      _ ≤ 1 := β.2
  have hHmeas : ∀ β : Θ, ∀ y : Fin k, Measurable (fun x => param β (x, y)) := by
    intro β y
    simp only [hparam]
    exact Finset.measurable_sum _ fun j _ => (hmeas j y).const_mul _
  have hHsup' : Measurable (fun S : Fin m → X =>
      EmpiricalRademacherComplexity (Proj1 (Set.range param)) S) := by
    rw [hrange]; exact hHsup
  have hmain := margin_bound_multiclass_continuous_param D k hk f hf param hcont hHb hHmeas m hm
    hHsup' ρ hρ δ hδ hδ1
  rw [hrange] at hmain
  refine hmain.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS β hβ
  have h1 := hS _ ⟨β, hβ, rfl⟩
  have h2 := empirical_margin_loss_le_exp_objective k m hk ρ hρ S f (fun z => ∑ j, β j * h j z)

  linarith
