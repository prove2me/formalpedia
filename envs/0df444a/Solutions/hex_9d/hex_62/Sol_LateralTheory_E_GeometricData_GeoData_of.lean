-- Prove2me | solution 1 for LateralTheory.E.GeometricData.GeoData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:41.18122+00:00
-- url     : https://prove2.me/submissions/14715687-956a-4d30-a968-8054e53dc918

import Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf
import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
  LateralTheory.E.ChartsGeom_vpaPf
open LateralTheory LateralTheory.E LateralTheory.E.GeometricData
namespace LateralTheory.E.GeometricData
theorem _root_.solution (hT : TopInt) (hL : LineOpens) (hN : EmbedNonDeg) (hE : EmbedAffine) : GeoData := by
  intro A _ _ Z p hIL hZ
  have hI : IsIntegral Z := hZ.1
  have hTop := hT A p hIL
  rcases hL A p hIL hZ with h | h
  · exact hE A p hI hTop h
  · exact hN A p hI hTop h
end LateralTheory.E.GeometricData
