-- Prove2me | solution 2 for GlobalTheory.T.exists_degenerationData_values_ultrametric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:33:21.847559+00:00
-- url     : https://prove2.me/submissions/d5202609-4163-4b4c-85f2-b39dd669ad21

import Mathlib
import Definitions.hex_37.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametric
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametricStatement
import Theorems.hex_f1.hex_8d.Thm_GlobalTheory_IntGauge_exists_intN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V], IsAdicComplete (IsLocalRing.maximalIdeal V) V → ∀ (D : DegData V (IsLocalRing.maximalIdeal V)), ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra (FractionRing V) C], CExt V (IsLocalRing.maximalIdeal V) C → ∃ (N : NumD C) (ν : NumOf D.toPre C N), ν.IntN := by
  first | exact @GlobalTheory.IntGauge.exists_intN | exact GlobalTheory.IntGauge.exists_intN | (intros; apply GlobalTheory.IntGauge.exists_intN <;> assumption)
end _root_.GlobalTheory.T
