-- Prove2me | solution 1 for GlobalTheory.DerivExt.sec_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:55:14.12086+00:00
-- url     : https://prove2.me/submissions/edebd368-ca80-476e-98d8-50a9e0fe8c31

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_80.hex_b1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsDerivationNonPthPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.DerivExt
open TrivSqZeroExt
variable {K : Type} [Field K]
namespace GlobalTheory.DerivExt
theorem _root_.solution (R : Subring (TrivSqZeroExt K K)) (h0 : ∀ r ∈ R, r.fst = 0 → r = 0)
    (hinv : ∀ r ∈ R, r.fst ≠ 0 → ∃ t ∈ R, r * t = 1) (a : fieldOf R hinv) :
    sec R h0 hinv a ∈ R ∧ (sec R h0 hinv a).fst = a :=
  Classical.choose_spec a.2
end GlobalTheory.DerivExt
