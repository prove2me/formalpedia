-- Prove2me | solution 1 for LateralTheory.E.ChartGeoPf.chartStdGeo_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:56:19.744016+00:00
-- url     : https://prove2.me/submissions/ce888f6d-3e74-4f76-8413-55681d561406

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
theorem _root_.solution : ChartStdGeo := by
  intro X S p n _ x W hxW
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := p) x
  obtain ⟨g, hgW, hxg⟩ := hV.exists_basicOpen_le ⟨x, hxW⟩ hxV
  refine ⟨U, hU, X.basicOpen g, hV.basicOpen g, (X.basicOpen_le g).trans e, hxg, hgW, ?_⟩
  have := hV.isLocalization_basicOpen g
  have h1 : (algebraMap Γ(X, V) Γ(X, X.basicOpen g)).IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway g
  have h3 := h1.comp hf
  rw [zero_add] at h3
  convert h3 using 1
  rw [← Scheme.Hom.appLE_map p e (homOfLE (X.basicOpen_le g)).op]
  rfl
end LateralTheory.E.ChartGeoPf
