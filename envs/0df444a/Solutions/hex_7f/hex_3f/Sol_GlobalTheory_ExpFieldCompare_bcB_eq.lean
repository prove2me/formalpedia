-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.bcB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:51.516486+00:00
-- url     : https://prove2.me/submissions/d36e6933-841d-4d59-acfd-bf4dfecbf7ed

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution : IndefiniteRowSideFullHecke.BaseChangeCharts.bcB D F = famMap D (FractionRing R) F := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [famMap_fst, IndefiniteRowSideFullHecke.BaseChangeCharts.bcB, whiskerRight_fst]; rfl
  · exact (IndefiniteRowSideFullHecke.BaseChangeCharts.bcB_prB D F).trans (famMap_snd D _ F).symm
end GlobalTheory.ExpFieldCompare
