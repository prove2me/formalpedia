-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.topStart_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T20:59:10.350783+00:00
-- url     : https://prove2.me/submissions/ea900434-c82d-4b2f-b0cf-a141eafe2604

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) : Function.Injective (topStart X) := by
  intro j j' h
  have h1 : (evenTops X.TT).get j = (evenTops X.TT).get j' := congrArg Subtype.val h
  have hnd : (evenTops X.TT).Nodup := Finset.sort_nodup _ _
  exact hnd.get_inj_iff.mp h1
end Formalism.MainNotions.ColumnSystems.Pf
