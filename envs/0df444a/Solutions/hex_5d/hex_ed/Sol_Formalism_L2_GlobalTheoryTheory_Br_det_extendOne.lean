-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.det_extendOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:22:49.271613+00:00
-- url     : https://prove2.me/submissions/e9c13b8b-6b11-437c-a2f9-fb62b28ed6f5

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (g : Matrix (Fin n) (Fin n) R) : (blk1 g).det = g.det := by
  simp [blk1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
end Formalism.L2.GlobalTheoryTheory.Br
