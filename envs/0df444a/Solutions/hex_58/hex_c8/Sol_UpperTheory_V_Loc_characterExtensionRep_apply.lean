-- Prove2me | solution 1 for UpperTheory.V.Loc.characterExtensionRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:55:27.122714+00:00
-- url     : https://prove2.me/submissions/6b9841f7-4e5a-456d-b470-ee6de7a55289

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
theorem _root_.solution (a b : G →* Bˣ) (x : G → B) (hx : ∀ g h, x (g * h) = x g + ((a / b) g : Bˣ) * x h) (g : G)
    (v : B × B) : ext2 a b x hx g v = ((a g : B) * v.1 + x g * b g * v.2, (b g : B) * v.2) := rfl
end UpperTheory.V.Loc
