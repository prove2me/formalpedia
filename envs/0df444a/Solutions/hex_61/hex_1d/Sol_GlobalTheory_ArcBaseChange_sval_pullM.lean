-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.sval_pullM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:44.33038+00:00
-- url     : https://prove2.me/submissions/4df18d98-f016-4340-b96c-7d886b1cd38a

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_2e.hex_b6.Thm_GlobalTheory_ArcBaseChange_valR_spMap_field
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] {X Y Y' Z : Scheme.{0}}
variable {π : Y ⟶ Sp K} {π' : Y' ⟶ Sp F} {f : K →+* F} {p : Y' ⟶ Y} (hp : p ≫ π = π' ≫ spMap f)
  {L : LB Z} {q : Y ⟶ Z} {q' : Y' ⟶ Z} (hq : q' = p ≫ q)
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution (m : ℕ) (s : SecM π L q m) (x : Sp K ⟶ Y) (x' : Sp F ⟶ Y') (hx : x' ≫ p = spMap f ≫ x)
    (j : L.ι) (h : ⊤ ≤ (x' ≫ q') ⁻¹ᵁ L.U j) :
    ArcPts.sval (show SecP L q' m from pullM hp hq m s) x' j = f (ArcPts.sval (show SecP L q m from s) x j) := by
  refine (valR_res x' (wchart_eq (fun _ => hq) (fun _ => j)).le (le_wchart h) _).trans ?_
  refine (valR_comp x' p _ _).symm.trans ?_
  rw [hx]
  exact valR_spMap_field f x _ _
end GlobalTheory.ArcBaseChange
