-- Prove2me | solution 1 for GlobalTheory.T.isIntegral_of_smooth_geomIrreducible_over_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:34:50.417801+00:00
-- url     : https://prove2.me/submissions/9347bc05-6ca9-4042-b0cf-b1bb0e64b3ab

import Mathlib
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatio
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatioStatement
import Theorems.hex_a8.hex_a4.Thm_GlobalTheory_MumInt_isIntegral_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (M : Modif R) (G : Over M.S), Smooth G.hom → GeometricallyIrreducible G.hom → Nonempty G.left → IsIntegral G.left := by
  first | exact @GlobalTheory.MumInt.isIntegral_of_smooth | exact GlobalTheory.MumInt.isIntegral_of_smooth | (intros; apply GlobalTheory.MumInt.isIntegral_of_smooth <;> assumption)
end _root_.GlobalTheory.T
