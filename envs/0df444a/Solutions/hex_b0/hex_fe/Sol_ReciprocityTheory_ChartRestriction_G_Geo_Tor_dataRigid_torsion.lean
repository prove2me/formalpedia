-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.dataRigid_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:14.599205+00:00
-- url     : https://prove2.me/submissions/6f5f2119-55b5-4df2-9ba9-95da57ba50ae

import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Theorems.hex_c1.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_wTriv
import Theorems.hex_bc.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dataRigid_torsion_of_trivial
import Theorems.hex_1e.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gammaTriv
import Theorems.hex_93.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_thetaTriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : Out.GlobalFnsSt) (hF : LatFinOrdSt) (hK : LatMinkowskiSt) (hBe : GammaBetaSt)
    (hMo : GammaModMSt) (h1 : ThetaFixMbSt) (h2 : ThetaWeilSt) (h3 : SerreAllSt) : DataRigidTorsion :=
  dataRigid_torsion_of_trivial (gammaTriv hBe hMo hF hK) (thetaTriv h1 h2 h3) (wTriv hG)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
