-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.greenDdcOrigin_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:28.417129+00:00
-- url     : https://prove2.me/submissions/1bfe8c8c-c4cf-43b3-b145-2a81893e41f1

import Definitions.hex_47.hex_a7.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenPolar
import Definitions.hex_e3.hex_c2.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LeviOneEqLaplacianThm
import Theorems.hex_a5.hex_82.Thm_ReciprocityTheory_AnForm_A_greenDdcOrigin_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open GreenFunction
noncomputable section
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution : GreenDdcOriginStatement := greenDdcOrigin_main
end ReciprocityTheory.AnForm.A
