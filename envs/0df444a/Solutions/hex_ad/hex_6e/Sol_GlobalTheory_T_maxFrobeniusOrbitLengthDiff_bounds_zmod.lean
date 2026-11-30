-- Prove2me | solution 1 for GlobalTheory.T.maxFrobeniusOrbitLengthDiff_bounds_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:50:21.234035+00:00
-- url     : https://prove2.me/submissions/d3a02b52-1e96-43ee-ae63-9cef2c71c87b

import Mathlib
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_1e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmodStatement
import Theorems.hex_f6.hex_76.Thm_GlobalTheory_BK_maxPeriod_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l e a : ℕ), l.Prime → 1 ≤ a → e + 1 = l ^ a → ∀ (Sig : Finset (ZMod e)) (N : ℕ), (∀ c ∈ Sig, (l : ZMod e) * c ∈ Sig) → (0 : ZMod e) ∈ Sig → Sig.card ≤ N → 2 ≤ N → 1 ≤ maxPeriod l Sig ∧ 4 * maxPeriod l Sig ≤ N ^ 2 ∧ ∀ c ∈ Sig, frobPeriod l c ≤ maxPeriod l Sig := by
  first | exact @GlobalTheory.BK.maxPeriod_bounds | exact GlobalTheory.BK.maxPeriod_bounds | (intros; apply GlobalTheory.BK.maxPeriod_bounds <;> assumption)
end _root_.GlobalTheory.T
