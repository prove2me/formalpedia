-- Prove2me | solution 1 for GlobalTheory.SumDatum.append_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:24.418544+00:00
-- url     : https://prove2.me/submissions/85c98a55-72f6-43d7-9ca2-6913934ad335

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum
variable {R : Type*} [Semiring R]
namespace GlobalTheory.SumDatum
theorem _root_.solution {m n : ℕ} (x : Fin m → R) (y : Fin n → R) :
    Fin.append x y = 0 ↔ x = 0 ∧ y = 0 :=
  ((appendEquiv R m n).map_eq_zero_iff (x := (x, y))).trans Prod.mk_eq_zero
end GlobalTheory.SumDatum
