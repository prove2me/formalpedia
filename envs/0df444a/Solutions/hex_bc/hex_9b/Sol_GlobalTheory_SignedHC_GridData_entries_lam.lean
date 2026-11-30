-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.entries_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:39:06.009364+00:00
-- url     : https://prove2.me/submissions/cd023bc2-a22a-464e-b803-32cac0653339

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
variable {G}
variable (G)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution : entries G.lam = G.tops ∪ G.cloudHalf := by
  rw [lam, entries_union, entries_plus, entries, image_image]; rfl
end GlobalTheory.SignedHC.GridData
