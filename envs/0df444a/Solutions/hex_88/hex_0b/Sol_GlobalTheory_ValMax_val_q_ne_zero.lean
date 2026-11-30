-- Prove2me | solution 1 for GlobalTheory.ValMax.val_q_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:04.891556+00:00
-- url     : https://prove2.me/submissions/dd7d90e4-6106-4b10-8b89-d30ce8b70700

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatDegreeMinpolyLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ValMax
variable {Ω : Type} [Field Ω]
variable [Algebra ℚ Ω]
namespace GlobalTheory.ValMax
theorem _root_.solution (V : ValuationSubring Ω) {q : ℕ} (hq : q.Prime) :
    V.valuation (q : Ω) ≠ 0 := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  rw [Valuation.ne_zero_iff]
  exact Nat.cast_ne_zero.2 hq.ne_zero
end GlobalTheory.ValMax
