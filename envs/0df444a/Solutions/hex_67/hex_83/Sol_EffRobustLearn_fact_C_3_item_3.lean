-- Prove2me | solution 1 for EffRobustLearn.fact_C_3_item_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:50:29.335842+00:00
-- url     : https://prove2.me/submissions/8191e39e-3774-4676-be05-0914b39c66a9

import Mathlib
import Definitions.hex_5f.hex_a8.Def_EffRobustLearn_rademacherD

open MeasureTheory

open EffRobustLearn

namespace EffRobustLearnAux

theorem sSup_conv {X : Type*} (H : Set (X → ℝ)) (φ : (X → ℝ) → ℝ) (hφ : IsLinearMap ℝ φ)
    (B : ℝ) (hB : ∀ f ∈ H, φ f ≤ B) :
    sSup (φ '' convexHull ℝ H) = sSup (φ '' H) := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddAbove (φ '' H) := ⟨B, by rintro _ ⟨f, hf, rfl⟩; exact hB f hf⟩
  have hsub : convexHull ℝ H ⊆ {g | φ g ≤ sSup (φ '' H)} := by
    apply convexHull_min
    · intro f hf
      exact le_csSup hbdd ⟨f, hf, rfl⟩
    · exact convex_halfSpace_le hφ _
  have hmono : φ '' H ⊆ φ '' convexHull ℝ H := Set.image_mono (subset_convexHull ℝ H)
  have hne' : (φ '' H).Nonempty := hne.image φ
  apply le_antisymm
  · apply csSup_le (hne'.mono hmono)
    rintro _ ⟨g, hg, rfl⟩
    exact hsub hg
  · refine csSup_le_csSup ⟨sSup (φ '' H), ?_⟩ hne' hmono
    rintro _ ⟨g, hg, rfl⟩
    exact hsub hg

end EffRobustLearnAux

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (H : Set (X → ℝ)) (hH : ∀ f ∈ H, ∀ x, |f x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    rademacherD D n (convexHull ℝ H) = rademacherD D n H := by
  unfold rademacherD
  congr 1
  funext s
  unfold FoundationsML.SVM.EmpiricalRademacherComplexity
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine EffRobustLearnAux.sSup_conv H _ ?_ ((1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ)) ?_
  · constructor
    · intro f g
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · intro c f
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  · intro f hf
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have h := abs_le.mp (hH f hf (s i))
    split_ifs <;> linarith [h.1, h.2]
