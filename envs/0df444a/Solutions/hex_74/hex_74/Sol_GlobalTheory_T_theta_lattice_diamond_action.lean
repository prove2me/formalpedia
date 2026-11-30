-- Prove2me | solution 1 for GlobalTheory.T.theta_lattice_diamond_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:19:55.431127+00:00
-- url     : https://prove2.me/submissions/7cf4f913-7c95-4474-add6-2831d774f883

import Mathlib
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondAction
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Theorems.hex_16.hex_07.Thm_GlobalTheory_CyclotomicQExpansion_thN_isThB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (A : ValuationSubring Ω) (N l : ℕ) [Fact l.Prime], (∃ φ : ℂ → ℂ, X.an X.jK = (φ : Mero) ∧ DifferentiableOn ℂ φ Hs) → l ≠ 2 → ¬ l ∣ N → 5 ≤ N → ((l : Ω) ∈ A.nonunits) → ∀ (n w d : ℕ), Odd w → d.Coprime N → ∀ b : X.Fn l, b ∈ X.B N l w →
  IsThB X A N l n (X.act l (sgD N l d : Matrix (Fin 2) (Fin 2) ℤ) b) (thN X A N l n d b) ∧ IsLat 1 (thN X A N l n d b) := by
  first | exact @GlobalTheory.CyclotomicQExpansion.thN_isThB | exact GlobalTheory.CyclotomicQExpansion.thN_isThB | (intros; apply GlobalTheory.CyclotomicQExpansion.thN_isThB <;> assumption)
end _root_.GlobalTheory.T
