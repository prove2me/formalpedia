-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.nuExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:11:48.808936+00:00
-- url     : https://prove2.me/submissions/fe7fd1c8-5d16-4c4e-994e-d405c045ee13

import Definitions.hex_4d.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtPf
import Definitions.hex_38.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtB
import Definitions.hex_db.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtDone
import Theorems.hex_70.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_nuExt_of
import Theorems.hex_15.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secB_dvd_of_vge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution : NuExtSt :=
  nuExt_of fun _ _ _ _ _ hϖ _ _ hv _ _ _ hE _ hr f hf => secB_dvd_of_vge hϖ hv hE hr f hf
end ReciprocityTheory.ChartRestriction.G.DVR
