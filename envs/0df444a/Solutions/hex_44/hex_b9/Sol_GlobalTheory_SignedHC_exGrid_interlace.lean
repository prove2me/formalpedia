-- Prove2me | solution 1 for GlobalTheory.SignedHC.exGrid_interlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:42.066132+00:00
-- url     : https://prove2.me/submissions/6c73f2c7-1182-4ec0-948b-3a12ca01c91a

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
theorem _root_.solution : HeInterlace exGrid.lam exGrid.parD0 ∧
    StrictInterlace (exGrid.weightX 2) (entries (exGrid.parD 2 2)) ∧
    ¬ StrictInterlace (exGrid.weightX 1) (entries (exGrid.parD 2 2)) := by decide +kernel
end GlobalTheory.SignedHC
