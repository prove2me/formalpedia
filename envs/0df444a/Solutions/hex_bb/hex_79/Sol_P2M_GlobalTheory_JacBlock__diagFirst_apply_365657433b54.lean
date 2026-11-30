-- Prove2me | solution 1 for P2M_GlobalTheory_JacBlock__diagFirst_apply_365657433b54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:58.796064+00:00
-- url     : https://prove2.me/submissions/0d3da59f-0c4c-4856-9d8d-37eb87547baa

import Mathlib
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JacBlock₂
open scoped Matrix
variable {k : Type} [Field k]
namespace GlobalTheory.JacBlock₂
theorem _root_.solution {d : ℕ} (x : kˣ) (i j : Fin d) :
    (diagFirst (d := d) x).1 i j = if i = j then (if i.1 = 0 then (x : k) else 1) else 0 := by
  simp [diagFirst, Matrix.diagonal_apply]
end GlobalTheory.JacBlock₂
