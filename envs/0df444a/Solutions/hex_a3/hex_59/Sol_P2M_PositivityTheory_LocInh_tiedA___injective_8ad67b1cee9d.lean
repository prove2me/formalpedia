-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_tiedA___injective_8ad67b1cee9d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:42.381484+00:00
-- url     : https://prove2.me/submissions/86e4e431-f4e0-4aee-a886-3716c84c9faf

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (P : LocPrime l) : Function.Injective P.ιB := fun a b h =>
  (P.PD (MainNotions.LocalSituation.botExt l)).ι_inj (((P.PD_ι _ a).trans h).trans (P.PD_ι _ b).symm)
end PositivityTheory.LocInh
