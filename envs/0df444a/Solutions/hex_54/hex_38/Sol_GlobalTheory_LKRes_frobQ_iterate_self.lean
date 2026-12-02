-- Prove2me | solution 1 for GlobalTheory.LKRes.frobQ_iterate_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:40:39.930467+00:00
-- url     : https://prove2.me/submissions/3646c0c5-b42d-4ae9-8d27-e04f8ef87cc8

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtFrobeniusIterateDegreeEqSelf
import Definitions.hex_6f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQIterateSelf
import Theorems.hex_24.hex_da.Thm_GlobalTheory_LKLoc_frobR_iterate_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes
namespace GlobalTheory.LKRes
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → ∀ x : Qr p r, (⇑(frobQ p r))^[r] x = x := by
  intro p _ r hr x
  have h : (⇑(frobQ p r) : Qr p r → Qr p r) = ⇑(GlobalTheory.LKLoc.frobR p (Q0 p) r) := rfl
  rw [h]
  exact GlobalTheory.LKLoc.frobR_iterate_self p (Q0 p) (by infer_instance) r hr x
end GlobalTheory.LKRes
