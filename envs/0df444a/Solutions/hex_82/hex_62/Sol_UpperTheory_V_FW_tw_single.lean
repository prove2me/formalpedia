-- Prove2me | solution 1 for UpperTheory.V.FW.tw_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:57:26.724093+00:00
-- url     : https://prove2.me/submissions/2d2793f7-bb82-4e20-b899-45620c4035ea

import Mathlib
import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.FW
namespace UpperTheory.V.FW
theorem _root_.solution {k G Q : Type} [CommRing k] [CommGroup G] [CommGroup Q] (χ : G →* kˣ) (π : G →* Q) (g : G) (a : k) :
    tw χ π (MonoidAlgebra.single g a) = MonoidAlgebra.single (π g) (a * χ g) := by
  simp [tw]
end UpperTheory.V.FW
