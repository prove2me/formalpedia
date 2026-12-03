-- Prove2me | solution 1 for GlobalTheory.CrisMaps.phiA_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:45:38.95282+00:00
-- url     : https://prove2.me/submissions/7f3f72c0-5b1a-4858-b2d4-925c015dd9d8

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Theorems.hex_b1.hex_f2.Thm_GlobalTheory_CrisMaps_phiA_eq
import Theorems.hex_b5.hex_7f.Thm_FrobeniusExtendsCris_Bridge_CrisMaps_frob_extends
import Theorems.hex_95.hex_84.Thm_GlobalTheory_CrisMaps_frob_extends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrisMaps
theorem _root_.solution (l : ℕ) [Fact l.Prime] : Extends (Per.φA l) (phiA l) := by
  rw [phiA_eq]; exact frob_extends l
end GlobalTheory.CrisMaps
