-- Prove2me | solution 1 for GlobalTheory.T.abelianPartsIsoLabels_of_thetaPoint_and_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:12.779397+00:00
-- url     : https://prove2.me/submissions/81b46357-d335-4d2d-889e-34790cc95401

import Mathlib
import Definitions.hex_f5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartsIsoLabelsOfThetaPointAndValues
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_bd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartsIsoLabelsOfThetaPointAndValuesStatement
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_Ex_AbPartIso_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → ThetaPtDeterminesSt → BrUthSt → UrCSt := by
  first | exact @GlobalTheory.Ex.AbPartIso.main | exact GlobalTheory.Ex.AbPartIso.main | (intros; apply GlobalTheory.Ex.AbPartIso.main <;> assumption)
end _root_.GlobalTheory.T
