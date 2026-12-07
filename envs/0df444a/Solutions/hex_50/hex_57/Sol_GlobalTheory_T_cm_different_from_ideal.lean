-- Prove2me | solution 1 for GlobalTheory.T.cm_different_from_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:18.945489+00:00
-- url     : https://prove2.me/submissions/19910c64-14ac-4191-85d7-aa6a25855d69

import Mathlib
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDifferentFromIdeal
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDifferentFromIdealStatement
import Theorems.hex_d0.hex_9e.Thm_GlobalTheory_FlatCore_CMDiff_cmDiffSt_of_idealSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : IdealSt → GlobalTheory.FlatCore.CMDiffSt := by
  first | exact @GlobalTheory.FlatCore.CMDiff.cmDiffSt_of_idealSt | exact GlobalTheory.FlatCore.CMDiff.cmDiffSt_of_idealSt | (intros; apply GlobalTheory.FlatCore.CMDiff.cmDiffSt_of_idealSt <;> assumption)
end _root_.GlobalTheory.T
