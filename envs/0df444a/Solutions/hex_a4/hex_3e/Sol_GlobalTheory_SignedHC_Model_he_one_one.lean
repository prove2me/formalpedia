-- Prove2me | solution 1 for GlobalTheory.SignedHC.Model.he_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:20:18.756164+00:00
-- url     : https://prove2.me/submissions/795552bf-a3ed-4ee4-a2f4-791b76ed9bdc

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model
namespace GlobalTheory.SignedHC.Model
theorem _root_.solution : ∀ z ∈ Icc (-6 : ℤ) 6,
    (HeInterlace {(5 / 2, true), (-3 / 2, false)} {((z : ℚ), false)} ↔ z ≤ -2) ∧
    (HeInterlace {(5 / 2, false), (-3 / 2, true)} {((z : ℚ), false)} ↔ 3 ≤ z) := by decide +kernel
end GlobalTheory.SignedHC.Model
