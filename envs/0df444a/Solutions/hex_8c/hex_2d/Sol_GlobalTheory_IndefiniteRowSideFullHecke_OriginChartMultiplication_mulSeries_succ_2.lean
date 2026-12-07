-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.OriginChartMultiplication.mulSeries_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:14.909666+00:00
-- url     : https://prove2.me/submissions/9b68cfca-ac28-4587-9b3d-47b1eb064c81

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_b2.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LawsChart
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_58.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_OriginChartMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OriginChartMultiplication
theorem solution {R : Type} [CommRing R] {d : ℕ} (F : FGLaw R d) (n : ℕ) :
    mulSeries F (n + 1) = F.add (mulSeries F n) (pt R d 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
