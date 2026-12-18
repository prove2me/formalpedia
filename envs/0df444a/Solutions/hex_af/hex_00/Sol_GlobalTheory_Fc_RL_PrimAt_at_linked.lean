-- Prove2me | solution 1 for GlobalTheory.Fc.RL.PrimAt.at_linked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:25:29.755947+00:00
-- url     : https://prove2.me/submissions/6f1ce9ce-af1c-4bbf-b728-b6be4c0a22e0

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_e5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParameters
import Theorems.hex_51.hex_25.Thm_GlobalTheory_Fc_RL_PrimAt_row
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_0a.hex_58.Thm_GlobalTheory_Fc_RL_At_of_row
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL GlobalTheory.Fc.RL.PrimAt
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL}
namespace GlobalTheory.Fc.RL.PrimAt
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP),
    RL.At (prmR N S Γ) R1.PeriodAdmissibilityAtBundlePoints :=
  fun _ N S Γ => At.of_row (row (prmR N S Γ) _)
end GlobalTheory.Fc.RL.PrimAt
