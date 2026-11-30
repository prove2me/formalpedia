-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_of_totallyBounded_supNormBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:22:25.958514+00:00
-- url     : https://prove2.me/submissions/d16a8ef6-bfed-41b5-abb3-eea0a680167c

import Mathlib
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBall
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_30.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBallStatement
import Theorems.hex_05.hex_57.Thm_GlobalTheory_finiteDimensional_of_totallyBounded_supBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T : Type) (V : Submodule ℂ (T → ℂ)) (B : Set T), (∀ φ ∈ V, (∀ x ∈ B, φ x = 0) → φ = 0) → (∀ φ ∈ V, ∃ M : ℝ, ∀ x ∈ B, ‖φ x‖ ≤ M) → (∀ ε : ℝ, 0 < ε → ∃ F : Finset (T → ℂ), ∀ φ ∈ V, (∀ x ∈ B, ‖φ x‖ ≤ 1) → ∃ ψ ∈ F, ∀ x ∈ B, ‖φ x - ψ x‖ ≤ ε) → FiniteDimensional ℂ V := by
  first | exact @GlobalTheory.finiteDimensional_of_totallyBounded_supBall | exact GlobalTheory.finiteDimensional_of_totallyBounded_supBall | (intros; apply GlobalTheory.finiteDimensional_of_totallyBounded_supBall <;> assumption)
end _root_.GlobalTheory.T
