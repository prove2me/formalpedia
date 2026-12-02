-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.stokes_of_resolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:56:02.70115+00:00
-- url     : https://prove2.me/submissions/e5775287-1578-480d-b3bd-3dc776619dfc

import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_e4.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedZ
import Theorems.hex_8c.hex_f0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_stokes_of___71a0598ad90a
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement) : StokesStatement :=
  stokes_of'' hE hB ReciprocityTheory.AnForm.M.byPartsSymm
end ReciprocityTheory.ChartRestriction.G.Geo
