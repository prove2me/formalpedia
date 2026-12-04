-- Prove2me | solution 1 for GlobalTheory.T.GeometricStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:59.031128+00:00
-- url     : https://prove2.me/submissions/a4f75271-6357-41a5-b705-76b19bec8ac4

import Mathlib
import Definitions.hex_b1.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatement
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_12.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatementStatement
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_CompanionTheory_UGeo_geo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.Geo := by
  first | exact @GlobalTheory.CompanionTheory.UGeo.geo | exact GlobalTheory.CompanionTheory.UGeo.geo | (intros; apply GlobalTheory.CompanionTheory.UGeo.geo <;> assumption)
end _root_.GlobalTheory.T
