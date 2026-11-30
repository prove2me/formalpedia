-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.exponential_chart_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:23:17.942875+00:00
-- url     : https://prove2.me/submissions/b5ea2d2d-012a-44b4-abe5-7c9694d8eca5

import Definitions.hex_5a.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfC
import Definitions.hex_ae.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPf
import Theorems.hex_95.hex_6c.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_expChart_of
import Theorems.hex_4d.hex_32.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_constant_change_holds
import Theorems.hex_71.hex_7f.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_shear_change_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution : ExpChart := EC.expChart_of EC.shear_change_holds EC.constant_change_holds
end Formalism.L2.SG.Pf.NcReal.JX
