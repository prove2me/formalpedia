-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.jordan_decomposition_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:12.400189+00:00
-- url     : https://prove2.me/submissions/2bc0b385-6fe8-45f4-b58b-f579240ee640

import Mathlib
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
import Theorems.hex_c9.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_nondegOn_of_gram
import Theorems.hex_68.hex_cc.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_isLatIn_pb
import Theorems.hex_73.hex_b2.Thm_Formalism_L2_SG_Pf_Cnt_jordan_splitting_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution : JordanExists := by
  intro K F V ι _ _ _ _ _ _ _ _ _ _ _ _ _ h X x 𝔞 hcm hfix _ hsymm _ hne _ hspan hdet hint 𝔭 h𝔭
  subst hspan
  exact (Formalism.L2.SG.Pf.Cnt.jordan_splitting_exists K F V hcm hfix h hsymm).1 _ _ (nondegOn_of_gram h x hdet)
    (isLatIn_pb x 𝔞 hne) hint 𝔭 h𝔭
end PI.UnitaryGroupMassFormula.CntFormula.R6
