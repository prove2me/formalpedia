-- Prove2me | solution 1 for GlobalTheory.T.adjoin_range_GL_eq_top_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:27.468818+00:00
-- url     : https://prove2.me/submissions/9a54a503-8bbf-40fb-b7fe-da7d2e9bb5eb

import Mathlib
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrix
import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_9f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrixStatement
import Theorems.hex_87.hex_41.Thm_GlobalTheory_adjoin_range_GL_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n : ℕ), Algebra.adjoin R ((fun x : GL (Fin n) R => (x : Matrix (Fin n) (Fin n) R)) '' Set.univ) = ⊤ := by
  first | exact @GlobalTheory.adjoin_range_GL_eq_top | exact GlobalTheory.adjoin_range_GL_eq_top | (intros; apply GlobalTheory.adjoin_range_GL_eq_top <;> assumption)
end _root_.GlobalTheory.T
