-- Prove2me | solution 1 for PositivityTheory.Xgn.PointOverExistence.aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:47:22.987628+00:00
-- url     : https://prove2.me/submissions/a3d77e36-f02c-42ad-9109-d3a674c50528

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_11.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPointOverNonvanishing
import Theorems.hex_4e.hex_23.Thm_P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b
import Theorems.hex_f7.hex_81.Thm_PositivityTheory_Xgn_PointOverExistence_cone_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.PointOverExistence
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace PositivityTheory.Xgn.PointOverExistence
theorem _root_.solution {y : (Σ k, ι k) → Ω} (t : K → Ω) {f : MRing ι} (hf : f ∈ mCoordIdeal y) :
    aeval (fun p : Σ k, ι k => t p.1 * y p) f = 0 := by
  have h0 : mConeMap y f = 0 := hf
  have h := map_aeval' (eval t : MvPolynomial K Ω →+* Ω)
    (fun p : Σ k, ι k => X p.1 * C (y p)) f
  rw [← cone_eq, h0, map_zero] at h
  rw [h]
  simp only [map_mul, eval_C, eval_X]
end PositivityTheory.Xgn.PointOverExistence
