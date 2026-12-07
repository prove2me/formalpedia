-- Prove2me | solution 1 for GlobalTheory.T.layeredAutomorphicData_exists_of_twoPasses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:57.424269+00:00
-- url     : https://prove2.me/submissions/47e7ce29-167d-47cc-9af0-53b8aa61f5e3

import Mathlib
import Definitions.hex_39.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LayeredAutomorphicDataExistsOfTwoPasses
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_71.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LayeredAutomorphicDataExistsOfTwoPassesStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ D : D7, Formalism.L2.Theta.VolTieG D → StandardLattice.VolumeEqMass₂ D) → ∀ (KP : GroupRetwisting.BaseP) (Q Q' : V4.Slot), GroupRetwisting.BaseCond KP → GroupRetwisting.FirstG KP Q → GroupRetwisting.ExportF KP Q → GroupRetwisting.SecondG KP Q Q' → RecAtG (fun K D Y => GroupRetwisting.FromCoreAt Q' K D Y ∧ DQ.TupUsedAt D ∧ DQ.TwAllAt D Y.nch Y.xd ∧ DQ.MtStableAt D) := by
  first | exact @GlobalTheory.Mem.Top.GroupRetwisting.recAtG_of_two_passes | exact GlobalTheory.Mem.Top.GroupRetwisting.recAtG_of_two_passes | (intros; apply GlobalTheory.Mem.Top.GroupRetwisting.recAtG_of_two_passes <;> assumption)
end _root_.GlobalTheory.T
