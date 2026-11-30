-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:19:03.27578+00:00
-- url     : https://prove2.me/submissions/3023edd4-a851-4d72-a708-af2f273eceaa

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : Fin P.nV) (i : ℕ) (F : P.Tup → P.Xsp) :
    TminusLin P v i F = P.Tminus v i F := rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
