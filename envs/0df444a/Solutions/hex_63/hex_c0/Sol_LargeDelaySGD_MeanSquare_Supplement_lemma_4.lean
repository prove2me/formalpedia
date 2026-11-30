-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:43.796849+00:00
-- url     : https://prove2.me/submissions/3651b77f-b47b-41b5-bd31-b56590c968f9

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty) :
    (∀ y yh : EuclideanSpace ℝ (Fin d),
      ‖proj X y - yh‖ ^ 2 - ‖proj X yh - yh‖ ^ 2 ≤ ‖y - yh‖ ^ 2) ∧
    ∀ xs ∈ solutionSet F μ X, ∀ y Δy : EuclideanSpace ℝ (Fin d),
      energyAt X xs (y + Δy) - energyAt X xs y ≤
        2 * inner ℝ Δy (proj X y - xs) + ‖Δy‖ ^ 2 := by
          have hspec : ∀ y : EuclideanSpace ℝ (Fin d),
              proj X y ∈ X ∧ ∀ w ∈ X, ‖y - proj X y‖ ≤ ‖y - w‖ := by
            intro y
            have hex : ∃ p ∈ X, ∀ w ∈ X, ‖y - p‖ ≤ ‖y - w‖ := by
              obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
                (show ContinuousOn (fun w => ‖y - w‖) X by fun_prop)
              exact ⟨p, hp, fun w hw => hmin hw⟩
            have : proj X y = Classical.choose hex := by
              show SolodovSvaiterVI.Alg21.projOnto X y = _
              unfold SolodovSvaiterVI.Alg21.projOnto
              rw [dif_pos hex]
            rw [this]
            exact Classical.choose_spec hex
          have hvi : ∀ y : EuclideanSpace ℝ (Fin d), ∀ w ∈ X,
              inner ℝ (y - proj X y) (w - proj X y) ≤ 0 := by
            intro y
            obtain ⟨hmem, hmin⟩ := hspec y
            have hne : Nonempty X := ⟨⟨_, hmem⟩⟩
            refine (norm_eq_iInf_iff_real_inner_le_zero hXcv hmem).1 ?_
            have hbdd : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin d))‖) :=
              ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
            apply le_antisymm
            · exact le_ciInf (fun w : X => hmin (w : EuclideanSpace ℝ (Fin d)) w.2)
            · exact ciInf_le hbdd (⟨proj X y, hmem⟩ : X)
          have part1 : ∀ y yh : EuclideanSpace ℝ (Fin d),
              ‖proj X y - yh‖ ^ 2 - ‖proj X yh - yh‖ ^ 2 ≤ ‖y - yh‖ ^ 2 := by
            intro y yh
            set a := proj X y
            set b := proj X yh
            have h1 : inner ℝ (y - a) (b - a) ≤ 0 := hvi y b (hspec yh).1
            have h2 : 0 ≤ ‖(a - y) - (b - yh)‖ ^ 2 := sq_nonneg _
            have e1 : a - yh = (a - y) + (y - yh) := by abel
            have e2 : y - yh = (y - a) + (a - b) + (b - yh) := by abel
            rw [e1, @norm_add_sq_real]
            rw [@norm_sub_sq_real] at h2
            have e3 : inner ℝ (a - y) (y - yh) = - ‖a - y‖ ^ 2 + inner ℝ (y - a) (b - a)
                + inner ℝ (a - y) (b - yh) := by
              rw [e2, inner_add_right, inner_add_right]
              have : y - a = -(a - y) := by abel
              have h' : a - b = -(b - a) := by abel
              rw [this, h']
              simp only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq]
            rw [e3]
            nlinarith [h1, h2]
          refine ⟨part1, ?_⟩
          intro xs _ y Δy
          have key := part1 y (y + Δy)
          unfold energyAt
          have hn : y - (y + Δy) = -Δy := by abel
          rw [hn, norm_neg] at key
          set a := proj X y
          set a' := proj X (y + Δy)
          have ea : ‖a - (y + Δy)‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a (y + Δy) + ‖y + Δy‖ ^ 2 :=
            norm_sub_sq_real _ _
          have ea' : ‖a' - (y + Δy)‖ ^ 2 = ‖a'‖ ^ 2 - 2 * inner ℝ a' (y + Δy) + ‖y + Δy‖ ^ 2 :=
            norm_sub_sq_real _ _
          rw [ea, ea'] at key
          simp only [inner_add_right] at key
          simp only [inner_sub_right, inner_add_left]
          rw [real_inner_comm y a, real_inner_comm Δy a, real_inner_comm y a', real_inner_comm Δy a'] at key
          linarith
