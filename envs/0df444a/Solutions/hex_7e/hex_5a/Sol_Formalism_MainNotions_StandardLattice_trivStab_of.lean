-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.trivStab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:32.962854+00:00
-- url     : https://prove2.me/submissions/7e2edfc3-8d20-418d-b967-c102cadc76d5

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
open scoped TensorProduct
attribute [instance] ColRep.nacg ColRep.ips
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) (h17 : adm17 D Lv) (hp : Conclusion4p D Lv) (hg : GBig D)
    (u : D.what₂.Word) : TrivStab D Lv u := h17 hg u (hp u)
end Formalism.MainNotions.StandardLattice
