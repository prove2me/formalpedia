-- Prove2me | solution 1 for Formalism.L2.SG.Pf.localModelAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:09:32.017993+00:00
-- url     : https://prove2.me/submissions/0ea6b95d-c829-4419-a025-61767f3c54dd

import Mathlib
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSN
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_c4.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValDiffProd
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_a9.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_HaarAlg
import Definitions.hex_4a.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_NormSt
import Definitions.hex_91.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSD
import Theorems.hex_03.hex_07.Thm_Formalism_L2_SG_Pf_localModelS_holds
import Theorems.hex_bb.hex_c0.Thm_Formalism_L2_SG_DataCut_localModelAt_of_KS
import Theorems.hex_5c.hex_01.Thm_Formalism_L2_SG_Pf_localModelK_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.L2.SG.DataInst.LocalModelAt D :=
  Formalism.L2.SG.DataCut.localModelAt_of_KS (localModelK_holds D) (localModelS_holds D)
end Formalism.L2.SG.Pf
