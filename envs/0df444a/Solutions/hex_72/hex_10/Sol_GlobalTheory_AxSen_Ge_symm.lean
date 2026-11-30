-- Prove2me | solution 1 for GlobalTheory.AxSen.Ge.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:35.487528+00:00
-- url     : https://prove2.me/submissions/3aca35c4-bfdc-4980-9e14-dc121d717ca7

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
import Theorems.hex_42.hex_22.Thm_GlobalTheory_AxSen_Ge_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AxSen
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
namespace GlobalTheory.AxSen
namespace _root_.GlobalTheory.AxSen.Ge
theorem _root_.solution {x y : K} {q : ℚ}
    (h : _root_.GlobalTheory.AxSen.Ge A ϖ (x - y) q) : _root_.GlobalTheory.AxSen.Ge A ϖ (y - x) q :=
  h.of_le (by rw [Valuation.map_sub_swap])
end _root_.GlobalTheory.AxSen.Ge
end GlobalTheory.AxSen
