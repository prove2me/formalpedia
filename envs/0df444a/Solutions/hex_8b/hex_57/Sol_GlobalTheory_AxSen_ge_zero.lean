-- Prove2me | solution 1 for GlobalTheory.AxSen.ge_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:42.411603+00:00
-- url     : https://prove2.me/submissions/4d0d82db-d483-4e1e-adef-9887c8d682ef

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff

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
namespace _root_.GlobalTheory.AxSen
theorem _root_.solution (q : ℚ) : _root_.GlobalTheory.AxSen.Ge A ϖ 0 q := by
  intro a b hb _
  rw [map_zero, zero_pow hb.ne']
  exact zero_le'
end _root_.GlobalTheory.AxSen
end GlobalTheory.AxSen
