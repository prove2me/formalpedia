-- Prove2me | solution 1 for GlobalTheory.T.exists_classicalThetaNormalForm_keyDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:14:29.13721+00:00
-- url     : https://prove2.me/submissions/51c3374e-7135-4811-bda5-20874275c60c

import Mathlib
import Definitions.hex_53.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaNormalFormKeyDatum
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaNormalFormKeyDatumStatement
import Theorems.hex_38.hex_47.Thm_GlobalTheory_MBLow_Cl_exists_NF
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (x : KeyIn ℂ) (hg : x.P.g = g), ∃ u τ a b c W, NF x hg u τ a b c W := by
  first | exact @GlobalTheory.MBLow.Cl.exists_NF | exact GlobalTheory.MBLow.Cl.exists_NF | (intros; apply GlobalTheory.MBLow.Cl.exists_NF <;> assumption)
end _root_.GlobalTheory.T
