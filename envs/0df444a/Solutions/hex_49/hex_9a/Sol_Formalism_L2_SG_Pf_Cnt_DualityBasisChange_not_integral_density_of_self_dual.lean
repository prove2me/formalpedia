-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.not_integral_density_of_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:51:39.734543+00:00
-- url     : https://prove2.me/submissions/62ad1f1b-3946-4339-9387-162d91c7a17b

import Mathlib
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Theorems.hex_b1.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locGlobIntE
import Theorems.hex_89.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_notIntDens_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (h1 : LocSelfDual) (hF : FrameBasisL) : NotIntDens :=
  notIntDens_of_steps h1 hF locGlobIntE
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
