-- Prove2me | solution 1 for UpperTheory.V.Loc.colRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:16:37.489893+00:00
-- url     : https://prove2.me/submissions/bcb1b484-deac-4972-9e8d-19e28f2f225d

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
namespace UpperTheory.V.Loc
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n B) (g : G) (v : n → B) :
    colRep r g v = (r g : Matrix n n B).mulVec v := rfl
end UpperTheory.V.Loc
