-- Prove2me | solution 1 for GlobalTheory.denseRange_map_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:08.027108+00:00
-- url     : https://prove2.me/submissions/32defc4b-a512-4b29-b45f-850c0e3c6554

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution {n : Type} :
    DenseRange (fun B : Matrix n n ℚ => B.map (Rat.castHom ℝ)) := by
  have h : DenseRange (Pi.map (fun _ : n => Pi.map (fun _ : n => ((↑) : ℚ → ℝ)))) :=
    DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))
  exact h
end GlobalTheory
