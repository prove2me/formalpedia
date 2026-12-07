-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:30.546407+00:00
-- url     : https://prove2.me/submissions/e111c1a3-44c8-42d7-8e10-2718eca848c5

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Theorems.hex_9a.hex_0c.Thm_P2M_PositivityTheory_LocInh__B_comp_d33a606b75c9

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
theorem _root_.solution (g : GQ l) (x : Acris) :
    Per6.σB g (Per6.cB l x) = Per6.cB l (ACris.galCris (Per6.toBot g) x) :=
  ((RingHom.comp_apply _ _ x).symm.trans (RingHom.congr_fun (σB_comp g) x)).trans
    (RingHom.comp_apply _ _ x)
end PositivityTheory.LocInh
