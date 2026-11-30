-- Prove2me | solution 1 for GlobalTheory.signEven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T05:56:14.929031+00:00
-- url     : https://prove2.me/submissions/3fd2dcfe-9574-4d46-9142-aac9016fc0d2

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_bc.hex_5b.Def_Formalism_JacquetSubsetSums_SeparationTR
import Definitions.hex_4f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignEven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.PacketSums.SignEven := by
  intro p q h
  apply Even.neg_one_pow
  rw [Nat.even_mul]
  rcases Nat.even_or_odd p with hp | hp
  · exact Or.inl hp
  · right
    rcases Nat.even_or_odd q with hq | hq
    · exact hq
    · exact absurd (hp.add_odd hq) (Nat.not_even_iff_odd.mpr h)
end GlobalTheory
