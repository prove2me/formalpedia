-- Prove2me | solution 1 for UpperTheory.V.Fr.chRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:10:46.290149+00:00
-- url     : https://prove2.me/submissions/010369af-24fd-426f-ae71-70082925a02e

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_2d.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnitaryThreeReflectionRight
import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution {k G : Type} [CommRing k] [Group G] (χ : G →* kˣ) (g : G) (x : k) :
    chRep χ g x = χ g * x := rfl
end UpperTheory.V.Fr
