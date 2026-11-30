-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.subset_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:07:52.854586+00:00
-- url     : https://prove2.me/submissions/31f3d6d2-0117-4420-accc-2e856d06d695

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P S : Finset (SV k)} (hSP : S ⊆ P) {u : SV k} (hu : u ∈ P \ S) : S ⊆ P.erase u :=
  fun x hx => mem_erase.2 ⟨fun e => (mem_sdiff.1 hu).2 (by rw [← e]; exact hx), hSP hx⟩
end GlobalTheory.Chamber.DampedCone
