-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.covolRef_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:45:06.024484+00:00
-- url     : https://prove2.me/submissions/4686f1f8-9b44-4d7c-a725-8cee20e8dd4e

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXLeb
import Definitions.hex_ab.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCR
import Theorems.hex_39.hex_ff.Thm_Formalism_L2_SG_Pf_NcReal_JX_covolRef_of
import Theorems.hex_7b.hex_b8.Thm_Formalism_L2_SG_Pf_NcReal_JX_covolN_of_coordCovol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (hC : LsNc5.CoordCovol) (hB : RefNBox) : CovolRef :=
  covolRef_of (covolN_of_coordCovol hC) hB
end Formalism.L2.SG.Pf.NcReal.JX
