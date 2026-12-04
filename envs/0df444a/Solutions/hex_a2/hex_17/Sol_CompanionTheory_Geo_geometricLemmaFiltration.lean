-- Prove2me | solution 1 for CompanionTheory.Geo.geometricLemmaFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:36.945486+00:00
-- url     : https://prove2.me/submissions/3a83137c-55a9-48d4-b993-5e85577c72a9

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltration
import Definitions.hex_4e.hex_e3.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_LocalGeometry_Imports
import Theorems.hex_62.hex_68.Thm_GlobalTheory_CompanionTheory_GeoAssembly_jacquetOfInducedFiltration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace CompanionTheory.Geo
theorem _root_.solution : GlobalTheory.Published.GeometricLemmaFiltration :=
  fun k _ _ _ _ => GlobalTheory.CompanionTheory.GeoAssembly.jacquetOfInducedFiltration k
end CompanionTheory.Geo
