-- Prove2me | solution 1 for MindUploadingTheory.mut23_nonlinear_feature_recovery_boundary
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:52:17.542482+00:00
-- url     : https://prove2.me/submissions/579c0ce5-17a9-4f78-8722-bceed072209b

import Mathlib.Tactic.Linarith
import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
open scoped BigOperators
open MeasureTheory Set Filter

theorem solution {X Z : Type} (C : X → Z) (F : X → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (∃ g : Z → ℝ, ∀ x : X, |g (C x) - F x| ≤ ε) ↔
      ∀ x y : X, C x = C y → |F x - F y| ≤ 2*ε := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    have hx := hg x
    rw [hxy] at hx
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hg y)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    let S (z : Z) : Set ℝ := (fun y => F y - ε) '' {y | C y = z}
    refine ⟨fun z => sSup (S z), ?_⟩
    intro x
    have hmem : F x - ε ∈ S (C x) := ⟨x, rfl, rfl⟩
    have hub : ∀ r ∈ S (C x), r ≤ F x + ε := by
      rintro _ ⟨y, hy, rfl⟩
      have hyx := (abs_le.mp (h y x hy)).2
      linarith
    have hlo := le_csSup (show BddAbove (S (C x)) from ⟨_, hub⟩) hmem
    have hhi := csSup_le (show (S (C x)).Nonempty from ⟨_, hmem⟩) hub
    exact abs_le.mpr ⟨by linarith, by linarith⟩
