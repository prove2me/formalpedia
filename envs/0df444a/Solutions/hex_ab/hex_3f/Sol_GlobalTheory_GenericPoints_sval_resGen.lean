-- Prove2me | solution 1 for GlobalTheory.GenericPoints.sval_resGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:49:47.541294+00:00
-- url     : https://prove2.me/submissions/0366d287-051c-4e96-8732-781df38636a2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_89.hex_e7.Thm_GlobalTheory_GenericPoints_le_wchart
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
namespace GlobalTheory.GenericPoints
theorem _root_.solution {R K : Type} [CommRing R] [Field K] [Algebra R K] (G : Over (Sp R)) (L : LB G.left) (k : ℕ)
    (σ : Out.H0 L k) (x : Sp R ⟶ G.left) (y : Sp K ⟶ pullback G.hom (spMap (algebraMap R K)))
    (hy : y ≫ pullback.fst _ _ = spMap (algebraMap R K) ≫ x) {j : L.ι} (hj : ⊤ ≤ x ⁻¹ᵁ L.U j) :
    ArcPts.sval (L := L) (p := pullback.fst G.hom (spMap (algebraMap R K))) (m := k) (resGen G L k σ) y j =
      algebraMap R K (valR x (LB.wchart L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => j)) (σ.f (fun _ => j))) := by
  have hj' : ⊤ ≤ (y ≫ pullback.fst G.hom (spMap (algebraMap R K))) ⁻¹ᵁ L.U j := by
    rw [hy]; exact FormalValue.top_le_comp hj _
  refine (valR_res y (wchart_eq (φ := fun _ : Fin 1 => 𝟙 G.left) (fun _ => (Category.comp_id _).symm) _).le
    (le_wchart hj') _).trans ((valR_comp y _ _ _).symm.trans ?_)
  rw [hy]
  exact valR_spMap_comp _ x _ (le_wchart (p := 𝟙 G.left) hj) _
end GlobalTheory.GenericPoints
