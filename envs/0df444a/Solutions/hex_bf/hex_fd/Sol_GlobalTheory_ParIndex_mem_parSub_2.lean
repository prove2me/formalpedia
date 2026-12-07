-- Prove2me | solution 2 for GlobalTheory.ParIndex.mem_parSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:27.293122+00:00
-- url     : https://prove2.me/submissions/bd042bd2-0868-45de-a95d-56a11b1cf575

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
  exact Iff.rfl
