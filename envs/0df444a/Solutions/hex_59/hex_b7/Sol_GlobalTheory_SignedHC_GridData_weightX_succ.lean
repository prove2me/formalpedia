-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.weightX_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:10:42.340765+00:00
-- url     : https://prove2.me/submissions/f6477c9d-a3be-454e-97e6-561272b42f11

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
variable {G}
variable (G)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution (j : ℕ) : G.weightX (j + 1) = G.weightX j ∪ G.blockMPlus (j + 1) := by
  rw [weightX, weightX, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), biUnion_insert, union_assoc _ _ (G.blockMPlus _),
    union_comm (G.blockMPlus _)]
end GlobalTheory.SignedHC.GridData
