-- Prove2me | solution 1 for GlobalTheory.CrisMaps.sigA_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:56.459857+00:00
-- url     : https://prove2.me/submissions/1a201e95-1540-4fc4-8306-76c27b387df1

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_CrisMaps_sigA_eq
import Theorems.hex_47.hex_b0.Thm_FrobeniusExtendsStructure_Bridge_CrisMaps_gal_extends
import Theorems.hex_7a.hex_e3.Thm_GlobalTheory_CrisMaps_gal_extends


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
theorem _root_.solution (g : Per.Gq l) : Extends (Per.σA g) (sigA g) := by
  rw [sigA_eq]; exact gal_extends g
end GlobalTheory.CrisMaps
