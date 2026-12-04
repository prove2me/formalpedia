-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.covolN_of_coordCovol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:08:52.617741+00:00
-- url     : https://prove2.me/submissions/bf28a969-4df2-46d6-906b-fe99aaa8ae7a

import Mathlib
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Definitions.hex_ae.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NChartP
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Definitions.hex_d5.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXHU
import Definitions.hex_a5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXLeb
import Theorems.hex_a5.hex_fe.Thm_Formalism_L2_SG_Pf_NcReal_JX_lebHaar_holds
import Theorems.hex_4d.hex_69.Thm_Formalism_L2_SG_Pf_LsNc5_covolN_of_four
import Theorems.hex_cc.hex_11.Thm_Formalism_L2_SG_Pf_LsNc5_kapInj
import Theorems.hex_1b.hex_a0.Thm_Formalism_L2_SG_Pf_NcReal_JX_haarUnique_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (hC : LsNc5.CoordCovol) : LsNc5.CovolN := by
  exact LsNc5.covolN_of_four LsNc5.kapInj haarUnique_holds lebHaar_holds hC
end Formalism.L2.SG.Pf.NcReal.JX
