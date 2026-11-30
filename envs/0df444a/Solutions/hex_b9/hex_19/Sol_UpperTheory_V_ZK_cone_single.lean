-- Prove2me | solution 1 for UpperTheory.V.ZK.cone_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:31:54.129572+00:00
-- url     : https://prove2.me/submissions/0321d28b-5cac-4504-bea7-3364b8e063bb

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
namespace UpperTheory.V.ZK
theorem _root_.solution (a : G) (n : ℕ) (x : Fin n → G) (c : A) :
    cone A a n (Finsupp.single x c) = Finsupp.single (Fin.cons a x : Fin (n + 1) → G) c := by
  simp [cone]
end UpperTheory.V.ZK
