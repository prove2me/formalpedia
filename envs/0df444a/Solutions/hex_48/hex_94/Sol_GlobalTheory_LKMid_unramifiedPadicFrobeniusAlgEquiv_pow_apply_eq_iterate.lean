-- Prove2me | solution 1 for GlobalTheory.LKMid.unramifiedPadicFrobeniusAlgEquiv_pow_apply_eq_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:44.451346+00:00
-- url     : https://prove2.me/submissions/cc8c75aa-c22a-4e11-bd08-6ad50db811f0

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.LKMid
theorem _root_.solution (r : ℕ) (hr : 0 < r) (i : ℕ) (y : Qr p r) :
    (frobQEquiv p r hr ^ i) y = (⇑(frobQ p r))^[i] y := by
  induction i generalizing y with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, ih, Function.iterate_succ_apply] <;> rfl
end GlobalTheory.LKMid
