-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.coordinate_map_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:51:56.927446+00:00
-- url     : https://prove2.me/submissions/a5d85cfb-8dc3-4af5-a3de-4363234218f2

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (n : ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (x : MvPolynomial (Fin n × Fin n) R) :
    coordinateMap φ n (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.map φ x) :=
  IsLocalization.Away.lift_eq _ _ x
end Formalism.MainNotions.LemmaBAlt
