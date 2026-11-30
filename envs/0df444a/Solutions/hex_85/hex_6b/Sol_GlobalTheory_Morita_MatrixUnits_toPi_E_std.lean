-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.toPi_E_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:16.116987+00:00
-- url     : https://prove2.me/submissions/c656c6df-e53a-40d9-a31b-49bc0858b0de

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution (a i j : ι) (x : N) :
    U.toPi a (U.E i j x) = (stdUnits (R := R) (U.corner a)).E i j (U.toPi a x) := by
  rw [toPi_E]; ext k; simp [stdUnits, Pi.single_apply]
end GlobalTheory.Morita.MatrixUnits
