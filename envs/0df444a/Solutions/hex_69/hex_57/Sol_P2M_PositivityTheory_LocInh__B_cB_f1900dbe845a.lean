-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:19.31512+00:00
-- url     : https://prove2.me/submissions/4833ca81-1040-49d8-8cd4-a579b6c710c4

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Theorems.hex_75.hex_41.Thm_P2M_PositivityTheory_LocInh__B_comp_4a8b9f7a1504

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
theorem _root_.solution (x : Acris) : Per6.φB l (Per6.cB l x) = Per6.cB l (ACris.phi ℂ_[l] l x) :=
  ((RingHom.comp_apply _ _ x).symm.trans (RingHom.congr_fun (φB_comp l) x)).trans
    (RingHom.comp_apply _ _ x)
end PositivityTheory.LocInh
