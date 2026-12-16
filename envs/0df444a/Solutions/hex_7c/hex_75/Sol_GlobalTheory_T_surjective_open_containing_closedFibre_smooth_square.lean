-- Prove2me | solution 1 for GlobalTheory.T.surjective_open_containing_closedFibre_smooth_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:01.601211+00:00
-- url     : https://prove2.me/submissions/869ac9cd-b720-4918-a9ec-e3c408721e4a

import Mathlib
import Definitions.hex_96.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenContainingClosedFibreSmoothSquare
import Definitions.hex_4b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairUOver
import Definitions.hex_1c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenContainingClosedFibreSmoothSquareStatement
import Theorems.hex_00.hex_6b.Thm_GlobalTheory_Mum_NearSurj_surjective_of_open_closedFibre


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsLocalRing R] (U : Over (Sp R)), Smooth U.hom → Surjective U.hom → ∀ (V : (U ⊗ U).left.Opens), (∀ z : (U ⊗ U).left, (U ⊗ U).hom z = closedPoint R → z ∈ V) → Surjective (V.ι ≫ (U ⊗ U).hom) := by
  first | exact @GlobalTheory.Mum.NearSurj.surjective_of_open_closedFibre | exact GlobalTheory.Mum.NearSurj.surjective_of_open_closedFibre | (intros; apply GlobalTheory.Mum.NearSurj.surjective_of_open_closedFibre <;> assumption)
end _root_.GlobalTheory.T
