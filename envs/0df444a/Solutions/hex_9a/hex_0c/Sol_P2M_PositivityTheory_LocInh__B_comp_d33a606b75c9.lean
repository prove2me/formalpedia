-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_comp_d33a606b75c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:58.313214+00:00
-- url     : https://prove2.me/submissions/f954e8ab-85a6-4577-b4b5-81d05d489e57

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Theorems.hex_f0.hex_e0.Thm_PositivityTheory_LocInh_loc2_map_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
variable {l}
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) :
    (Per6.σB g).comp (Per6.cB l) = (Per6.cB l).comp (ACris.galCris (Per6.toBot g)) :=
  loc2_map_comp _ _ _ _ _
end PositivityTheory.LocInh
