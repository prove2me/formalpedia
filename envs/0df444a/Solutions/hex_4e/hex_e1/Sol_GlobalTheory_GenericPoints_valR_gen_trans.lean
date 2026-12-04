-- Prove2me | solution 1 for GlobalTheory.GenericPoints.valR_gen_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:48:15.553567+00:00
-- url     : https://prove2.me/submissions/2e60f6d1-ce01-4097-8249-e705465ce643

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
import Theorems.hex_12.hex_2a.Thm_GlobalTheory_TuplePoint_valR_mul_unit
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_TuplePoint_valR_res_unit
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
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] {Y Z : Scheme.{0}} {L : LB Z}
namespace GlobalTheory.GenericPoints
theorem _root_.solution (e : Y ⟶ Z) (t : LB.Gen (L.pull e)) (ht : t.IsGen) (y : Sp K ⟶ Y) (i j : L.ι)
    (hi : ⊤ ≤ (y ≫ e) ⁻¹ᵁ L.U i) (hj : ⊤ ≤ (y ≫ e) ⁻¹ᵁ L.U j) :
    valR y _ (t.s fun _ => i).val = valR (y ≫ e) _ (L.g i j).val * valR y _ (t.s fun _ => j).val := by
  have h : ⊤ ≤ y ⁻¹ᵁ (LB.wchart L (K := PUnit) (fun _ => e) (fun _ => i) ⊓
      LB.wchart L (K := PUnit) (fun _ => e) (fun _ => j)) :=
    fun z hz => ⟨Set.mem_iInter.2 fun _ => hi hz, Set.mem_iInter.2 fun _ => hj hz⟩
  have e1 := congrArg (fun u => valR y _ u.val) (ht (fun _ => i) (fun _ => j))
  refine (valR_res_unit y inf_le_left h _).symm.trans (e1.trans ((valR_mul_unit y h _ _).trans ?_))
  exact congrArg₂ (· * ·) ((valR_linComb_g y L e 1 _ _ h).trans (zpow_one _)) (valR_res_unit y inf_le_right h _)
end GlobalTheory.GenericPoints
