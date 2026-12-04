-- Prove2me | solution 1 for UpperTheory.V.Ws.Pp.isUp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:33:03.471697+00:00
-- url     : https://prove2.me/submissions/8279ce04-ce0c-44f3-bfbe-2817c2a8c392

import Definitions.hex_79.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_OfMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_bf.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_AdjMulSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pp
variable {R : Type} [CommRing R]
namespace UpperTheory.V.Ws.Pp
theorem _root_.solution (X : M4 R) : IsUp X ↔ X.BlockTriangular id := by
  unfold IsUp
  exact ⟨fun h i j hij => h i j hij, fun h i j hij => h hij⟩
end UpperTheory.V.Ws.Pp
