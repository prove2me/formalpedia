-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:39.88037+00:00
-- url     : https://prove2.me/submissions/c2306c7c-745d-4856-871f-4da949ea9659

import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {A X X' : Type} [CommRing A] [CommRing X] [CommRing X'] [Algebra A X] [Algebra A X'] (g : ℕ) (f : X →ₐ[A] X')
  (x : DD X g)
namespace UpperTheory.V.Pa
namespace DD
theorem _root_.solution (j) : (DD.map g f x).ep' j = f (x.ep' j) := rfl
end DD
end UpperTheory.V.Pa
