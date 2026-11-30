-- Prove2me | solution 1 for LateralTheory.E.ChartGeoPf.ChartGeo_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:56:17.534447+00:00
-- url     : https://prove2.me/submissions/1690d721-c005-436d-885a-45f8a612004c

import Definitions.hex_d5.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoGlue
import Definitions.hex_65.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.ChartGeoPf
namespace LateralTheory.E.ChartGeoPf
theorem _root_.solution (h1 : ChartStdGeo) (h2 : RangeKer) (h3 : QuotLoc) : LateralTheory.E.LeafChartAffPf.ChartGeo := by
  intro X Z S p ι _ d e _ _ x hx W hxW
  obtain ⟨U, hU, V, hV, hUV, hxV, hVW, hstd⟩ := h1 p (e + d) x W hxW
  letI : Algebra Γ(S, U) Γ(X, V) := (p.appLE U V hUV).hom.toAlgebra
  have h0 := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension e) (ι ≫ p) inferInstance ⟨U, hU⟩
    ⟨ι ⁻¹ᵁ V, hV.preimage ι⟩ ((le_refl (ι ⁻¹ᵁ V)).trans ((TopologicalSpace.Opens.map ι.base).map (homOfLE hUV)).le)
  rw [← Scheme.Hom.appLE_comp_appLE ι p U V (ι ⁻¹ᵁ V) hUV le_rfl, ← Scheme.Hom.app_eq_appLE,
    CommRingCat.hom_comp] at h0
  refine ⟨Γ(S, U), Γ(X, V), inferInstance, inferInstance, inferInstance, RingHom.ker (ι.app V).hom, hstd,
    fun P hP hI => h3 e _ _ _ (ι.app V).hom (ι.app_surjective V hV) h0 P hP hI,
    hV.fromSpec, inferInstance, ?_, ?_, fun y => h2 ι V hV y⟩
  · rw [hV.range_fromSpec]; exact hxV
  · rw [hV.range_fromSpec]; exact hVW
end LateralTheory.E.ChartGeoPf
