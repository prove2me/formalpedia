-- Prove2me | solution 1 for UpperTheory.V.KH.perm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:28.963998+00:00
-- url     : https://prove2.me/submissions/4579fb7c-aa23-45b9-b764-ee6477f96454

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.V.KH
theorem _root_.solution {G X : Type} [Group G] [MulAction G X] (g : G) (f : X →₀ ℤ) :
    perm G X g f = Finsupp.mapDomain (fun x : X => g • x) f := rfl
end UpperTheory.V.KH
