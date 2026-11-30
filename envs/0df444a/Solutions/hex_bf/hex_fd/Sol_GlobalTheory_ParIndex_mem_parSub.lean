-- Prove2me | solution 1 for GlobalTheory.ParIndex.mem_parSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:35.905505+00:00
-- url     : https://prove2.me/submissions/acabef02-ca16-44a8-8f7f-101ffc1ca8fa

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
namespace GlobalTheory.ParIndex
theorem _root_.solution {hr : r ≤ n} {H : Subgroup (GL (Fin r) κ)} {g : GL (Fin n) κ} :
    g ∈ parSub hr H ↔ g ∈ blockTri (blk2 r) ∧ upperLeftBlock hr g ∈ H := Iff.rfl
end GlobalTheory.ParIndex
