-- Prove2me | solution 1 for UpperTheory.V.Loc.contAction_colRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:17:56.327173+00:00
-- url     : https://prove2.me/submissions/2f3b7e98-cf0d-40da-8ed5-df8dcb6f1c53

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
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
namespace UpperTheory.V.Loc
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {r : G →* GL n B}
    (hr : Continuous fun g => (r g : Matrix n n B)) : ContAction (colRep r) :=
  Continuous.matrix_mulVec (hr.comp continuous_fst) continuous_snd
end UpperTheory.V.Loc
