-- Prove2me | solution 2 for GlobalTheory.T.exists_torsion_hom_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:55.192347+00:00
-- url     : https://prove2.me/submissions/04c8c748-08f1-427b-bc68-7bd9a72b9c7a

import Mathlib
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImage
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_9a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImageStatement
import Theorems.hex_24.hex_db.Thm_GlobalTheory_TorsRepMap_exists_repMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y N p₀, PairRep ψW k y N p₀ → ∃ v : overW W N ⟶ t.G, v ^ k = 1 ∧ ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (x : Sp F ⟶ N.left), OverGen F (overW W N) x → ∀ q : QkPt P.D.toPre F k, QkPtW.IsPullF F x p₀ q → IsImage P F k q (x ≫ v.left) := by
  first | exact @GlobalTheory.TorsRepMap.exists_repMap | exact GlobalTheory.TorsRepMap.exists_repMap | (intros; apply GlobalTheory.TorsRepMap.exists_repMap <;> assumption)
end _root_.GlobalTheory.T
