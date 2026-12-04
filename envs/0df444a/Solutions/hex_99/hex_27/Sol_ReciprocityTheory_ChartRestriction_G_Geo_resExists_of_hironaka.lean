-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.resExists_of_hironaka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:10:58.228781+00:00
-- url     : https://prove2.me/submissions/99783129-9a19-424c-b0cf-b726ffa747a4

import Definitions.hex_76.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterResExists
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_e4.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedZ
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Theorems.hex_f4.hex_40.Thm_ReciprocityTheory_AnForm_R_projLogResC_of_C
import Theorems.hex_1d.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_jacNotInP
import Theorems.hex_0b.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pcContract
import Theorems.hex_b8.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pcEquidim
import Theorems.hex_3f.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pcMinContract
import Theorems.hex_aa.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pcRadical
import Theorems.hex_fa.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists_of_projLogRes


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
theorem _root_.solution (h : ReciprocityTheory.AnForm.R.FinalTheorems.GFLogStC ∧ ReciprocityTheory.AnForm.R.FinalTheorems.FinTypeQE) :
    ResExistsStatement :=
  resExists_of_projLogRes (ReciprocityTheory.AnForm.R.projLogResC_of_C h.1 h.2) h.2 pcRadical pcEquidim pcMinContract
    jacNotInP pcContract
end ReciprocityTheory.ChartRestriction.G.Geo
