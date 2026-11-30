-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.extendOne_mul_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:23:02.321311+00:00
-- url     : https://prove2.me/submissions/e6e6c2a9-c016-4f83-8a6c-203bfef9834a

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
theorem _root_.solution (g : Matrix (Fin n) (Fin n) R) : blk1 g * inclusionAlt = inclusionAlt * g := by
  ext i j
  simp only [mul_apply, inclusionAlt, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  induction i using Fin.lastCases with
  | last =>
    have hne : ∀ x : Fin n, ¬ (Fin.last n = Fin.castSucc x) := fun x hx => (Fin.castSucc_lt_last x).ne' hx
    simp [blk1, hne, finSumFinEquiv_symm_last]
  | cast i =>
    simp [blk1, Fin.castSucc_inj]
end Formalism.L2.GlobalTheoryTheory.Br
