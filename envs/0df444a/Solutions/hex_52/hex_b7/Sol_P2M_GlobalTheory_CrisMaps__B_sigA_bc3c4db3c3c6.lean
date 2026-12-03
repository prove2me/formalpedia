-- Prove2me | solution 1 for P2M_GlobalTheory_CrisMaps__B_sigA_bc3c4db3c3c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:59.599418+00:00
-- url     : https://prove2.me/submissions/98d84e91-16f1-4df7-8c3d-949de5024f1c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_CrisMaps_sigA_eq
import Theorems.hex_13.hex_01.Thm_P2M_CrisFrobeniusAlgebraMap_Bridge_CrisMaps__B_algebraMap_5e6e05858b62
import Theorems.hex_c5.hex_2e.Thm_P2M_GlobalTheory_CrisMaps__B_algebraMap_0cae4a77f427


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
theorem _root_.solution (g : Per.Gq l) (x : Per.Acris l) :
    Per.σB g (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (sigA g x) := by
  rw [sigA_eq]; exact σB_algebraMap g x
end GlobalTheory.CrisMaps
