-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.a_sub_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:44:18.504147+00:00
-- url     : https://prove2.me/submissions/14ae6f9f-ea3c-4216-8f66-5b04ecd6b373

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
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution (i j : ℕ) : G.a i - G.a j = ((j : ℚ) - i) * G.ga := by unfold a; ring
end GlobalTheory.SignedHC.GridData
