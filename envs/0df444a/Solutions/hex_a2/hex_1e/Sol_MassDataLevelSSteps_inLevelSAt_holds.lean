-- Prove2me | solution 1 for MassDataLevelSSteps.inLevelSAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:46.758521+00:00
-- url     : https://prove2.me/submissions/b32b52a9-67d0-44bc-807a-3c9045910c82

import Mathlib
import Definitions.hex_d0.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_InLevelSAtOfParts
import Definitions.hex_50.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_KSpTop
import Definitions.hex_64.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_CMInst
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Definitions.hex_bd.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ProdNH
import Definitions.hex_b3.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobFromParts
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
import Definitions.hex_d4.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_PsiVMulVec
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_25.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_Assembly
import Theorems.hex_c3.hex_cf.Thm_MassDataLevelSSteps_levelSAll_holds
import Theorems.hex_24.hex_1d.Thm_MassDataLevelSSteps_cmInst_holds
import Theorems.hex_fa.hex_4b.Thm_MassDataLevelSSteps_frameStd_holds
import Theorems.hex_9e.hex_af.Thm_MassDataLevelSSteps_globFromParts_holds
import Theorems.hex_ee.hex_cd.Thm_MassDataLevelSSteps_globProd_holds
import Theorems.hex_bd.hex_22.Thm_MassDataLevelSSteps_haarIdxGlob_holds
import Theorems.hex_db.hex_15.Thm_MassDataLevelSSteps_haarIdxLoc_holds
import Theorems.hex_d9.hex_9f.Thm_MassDataLevelSSteps_inLevelSAt_of_parts
import Theorems.hex_42.hex_41.Thm_MassDataLevelSSteps_kSpCompact_holds
import Theorems.hex_f7.hex_fc.Thm_MassDataLevelSSteps_kSpOpen_holds
import Theorems.hex_c8.hex_e1.Thm_MassDataLevelSSteps_latAdapted_holds
import Theorems.hex_2f.hex_17.Thm_MassDataLevelSSteps_locLevi_holds
import Theorems.hex_f2.hex_e7.Thm_MassDataLevelSSteps_prodNH_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.L2.SG.TypedSets Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataLevelSSteps
theorem _root_.solution :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : LocIn (TypX X)) (A : AnIn), InLevelSAt X hb hK FdN FdN' u u' X0 L A :=
  inLevelSAt_of_parts levelSAll_holds kSpCompact_holds kSpOpen_holds cmInst_holds frameStd_holds
    latAdapted_holds prodNH_holds globFromParts_holds haarIdxLoc_holds haarIdxGlob_holds locLevi_holds
    globProd_holds
end MassDataLevelSSteps
