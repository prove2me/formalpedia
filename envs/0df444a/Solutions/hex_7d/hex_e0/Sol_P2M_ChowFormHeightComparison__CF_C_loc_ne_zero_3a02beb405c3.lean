-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_3a02beb405c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:49:24.94083+00:00
-- url     : https://prove2.me/submissions/ed4f74ee-1b41-4b9d-a198-1ef266b86088

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Theorems.hex_c7.hex_c1.Thm_P2M_ChowFormHeightComparison__CF_C_loc_ne_zero_iff_637d5f7c08ec
import Theorems.hex_16.hex_f8.Thm_GlobalTheory_CxPts_exists_mem_ptsIn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m : ℕ}
variable {Z : Scheme.{0}} {B : LB Z} {p : Z ⟶ Sp R} {s : Fin m → B.Sec} {σ : R →+* ℂ}
variable {y y' : CxPts p σ} {i j : B.ι}
namespace ChowFormHeightComparison₂.CF.C
theorem _root_.solution (hE : Emb p s) (hi : y ∈ ptsIn p σ (B.U i)) : loc p s σ i y ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_mem_ptsIn hE.cover y
  intro h
  exact (loc_ne_zero_iff hi k).2 hk (congrFun h k)
end ChowFormHeightComparison₂.CF.C
