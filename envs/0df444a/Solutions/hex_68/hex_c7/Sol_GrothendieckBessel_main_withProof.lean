-- Prove2me | solution 1 for GrothendieckBessel.main_withProof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:04:47.789133+00:00
-- url     : https://prove2.me/submissions/bed066f8-6a32-48a8-bb00-8843c26fb15d

import Definitions.hex_69.hex_bc.Def_Lean_Code_Main
import Definitions.hex_fa.hex_7e.Def_Showcase_WithProofs
import Theorems.hex_04.hex_1f.Thm_GrothendieckBessel_main_proof


set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (f j) μ) ∧
      (∀ j t, t ∈ unitInterval → ‖f j t‖ ≤ 1) ∧
      ∀ j k,
        ⟪x k, x j⟫_ℂ =
          ∫ t in unitInterval, f j t * star (f k t) := by
  exact main_proof H x hx
end GrothendieckBessel
