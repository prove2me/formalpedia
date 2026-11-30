-- Prove2me | solution 1 for GlobalTheory.SignedHC.exGrid_parD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:13.744782+00:00
-- url     : https://prove2.me/submissions/991c09c6-3262-4f70-9b6d-bec1c199dfd9

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution : exGrid.parD 1 1 =
    plus {15, 14, 13, 2, 1, 0, -1, -3, -4, -5, -7} := by decide +kernel
end GlobalTheory.SignedHC
