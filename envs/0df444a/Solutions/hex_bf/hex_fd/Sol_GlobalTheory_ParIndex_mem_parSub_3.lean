-- Prove2me | solution 3 for GlobalTheory.ParIndex.mem_parSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:52.321916+00:00
-- url     : https://prove2.me/submissions/38e2c727-679c-44b0-bf31-5e009cf1b315

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [CommRing κ] {n r : ℕ}
theorem solution {hr : r ≤ n} {H : Subgroup (GL (Fin r) κ)} {g : GL (Fin n) κ} :
    g ∈ parSub hr H ↔ g ∈ blockTri (blk2 r) ∧ upperLeftBlock hr g ∈ H := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold parSub; try unfold blockTri; try unfold blk2; first | tauto | simp_all | grind | aesop)
