-- Prove2me | solution 1 for GlobalTheory.SignedHC.exGrid_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:17.746135+00:00
-- url     : https://prove2.me/submissions/211a9e94-23bf-49cc-a883-28f65d61b7ad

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
theorem _root_.solution : signature exGrid.lam = (5, 1) ∧ signature exGrid.parD0 = (4, 1) ∧
    ncGap exGrid.lam = ((8 : ℚ) : WithTop ℚ) ∧ ncGap exGrid.parD0 = ((6 : ℚ) : WithTop ℚ) ∧ exGrid.NearMid := by
  decide +kernel
end GlobalTheory.SignedHC
