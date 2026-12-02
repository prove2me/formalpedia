-- Prove2me | solution 1 for PI.LevelKSplit.W.Top6.levelSplitting_of_heisenberg_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:22:20.289157+00:00
-- url     : https://prove2.me/submissions/8606bd41-37b7-4531-9d36-835675745835

import Mathlib
import Definitions.hex_46.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevelSAllOfSemiNHSHeisLev
import Definitions.hex_d6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_SemiTop
import Definitions.hex_d2.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ModulusAllExtensions
import Definitions.hex_fc.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCAsmM
import Definitions.hex_86.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevelSAllOfHL
import Theorems.hex_74.hex_04.Thm_PI_LevelKSplit_W_MVA_modulus_all_extensions
import Theorems.hex_e9.hex_83.Thm_PI_LevelKSplit_W_NCA_normal_conjugation_all
import Theorems.hex_be.hex_18.Thm_PI_LevelKSplit_W_NC_levelSAll_of_semiNHS_heis_lev
import Theorems.hex_c5.hex_87.Thm_PI_LevelKSplit_W_SemiT_semidirect_topological_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.Top6
namespace PI.LevelKSplit.W.Top6
theorem _root_.solution (hH : PI.LevelKSplit.W.NC.HeisPAll) (hL : PI.LevelKSplit.W.NC.LevPAll) :
    PI.LevelKSplit.LevelSAll :=
  PI.LevelKSplit.W.NC.levelSAll_of_semiNHS_heis_lev PI.LevelKSplit.W.SemiT.semidirect_topological_all hH hL
    PI.LevelKSplit.W.MVA.modulus_all_extensions PI.LevelKSplit.W.NCA.normal_conjugation_all
end PI.LevelKSplit.W.Top6
