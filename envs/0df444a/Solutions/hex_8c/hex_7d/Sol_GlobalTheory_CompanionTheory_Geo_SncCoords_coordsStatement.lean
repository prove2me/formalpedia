-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Geo.SncCoords.coordsStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:25:10.893524+00:00
-- url     : https://prove2.me/submissions/9ea9cba7-5a70-4349-8a90-8f0f089b9635

import Mathlib
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesExtendingRegularParameters
import Definitions.hex_0f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KaehlerBasisSpreadsToNeighbourhoodStatement
import Definitions.hex_0b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothLocalRingFreeDifferentialsStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RegularSequenceGermsRegularLocalStatement
import Definitions.hex_1b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KaehlerBasisOnLocalizationAwayStatement
import Definitions.hex_cf.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSncCoordsOfLocal
import Theorems.hex_27.hex_30.Thm_GlobalTheory_CompanionTheory_Geo_SncCoords_relDim_of_dense
import Theorems.hex_23.hex_29.Thm_GlobalTheory_CompanionTheory_Geo_SncCoords_point_coords
import Theorems.hex_c2.hex_d3.Thm_GlobalTheory_CompanionTheory_Geo_SncCoords_hasSncCoords_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo GlobalTheory.CompanionTheory.Geo.SncCoords
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R ReciprocityTheory.ChartRestriction.G.Geo.ResK
namespace GlobalTheory.CompanionTheory.Geo.SncCoords
theorem _root_.solution : CoordsStatement := by
  intro K _ _ D Y g W T hT hc hs hW hWD hsnc
  have hD : SmoothOfRelativeDimension D g := relDim_of_dense g D W hW hWD
  exact ⟨hD, hasSncCoords_of_local D g T (point_coords K D Y g T hT hD hsnc)⟩
end GlobalTheory.CompanionTheory.Geo.SncCoords
