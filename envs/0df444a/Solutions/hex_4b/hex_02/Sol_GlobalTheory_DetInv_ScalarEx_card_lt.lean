-- Prove2me | solution 1 for GlobalTheory.DetInv.ScalarEx.card_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:07.519574+00:00
-- url     : https://prove2.me/submissions/c362a723-8af4-4b2c-9b7f-cb7bf43901da

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.ScalarEx
namespace GlobalTheory.DetInv.ScalarEx
theorem _root_.solution {N a : ℕ} (h : a ≤ N) : Fintype.card {i : Fin N // (i : ℕ) < a} = a := by
  rw [Fintype.card_subtype, Fin.card_filter_val_lt]
  exact min_eq_right h
end GlobalTheory.DetInv.ScalarEx
