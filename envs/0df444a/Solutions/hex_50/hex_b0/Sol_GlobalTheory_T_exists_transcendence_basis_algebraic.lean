-- Prove2me | solution 1 for GlobalTheory.T.exists_transcendence_basis_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:52.1958+00:00
-- url     : https://prove2.me/submissions/0af7da1f-fc1d-48ac-8800-a4706eceb530

import Mathlib
import Definitions.hex_bc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranscendenceBasisAlgebraic
import Mathlib
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranscendenceBasisAlgebraicStatement
import Theorems.hex_fa.hex_92.Thm_GlobalTheory_exists_finite_transcendenceBasis_in_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (m : ℕ) (a : Fin m → C), ∃ (d : ℕ) (t : Fin d → C), AlgebraicIndependent k t ∧ ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range t)) (a j) := by
  first | exact @GlobalTheory.exists_finite_transcendenceBasis_in_family | exact GlobalTheory.exists_finite_transcendenceBasis_in_family | (intros; apply GlobalTheory.exists_finite_transcendenceBasis_in_family <;> assumption)
end _root_.GlobalTheory.T
