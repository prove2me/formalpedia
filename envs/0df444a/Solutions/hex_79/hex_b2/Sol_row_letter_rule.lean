-- Prove2me | solution 1 for row_letter_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:14:05.735398+00:00
-- url     : https://prove2.me/submissions/91ac2fbe-1b52-4223-a866-26793a4281ab

import Mathlib
import Definitions.hex_24.hex_f7.Def_Formalism_PeriodIntegrals_RowLetter
import Definitions.hex_a2.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_Development
import Definitions.hex_8b.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_ChainRule
import Definitions.hex_95.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_NvFalseEq
import Definitions.hex_b5.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RowLetter
import Theorems.hex_54.hex_11.Thm_PI_RL_W_chainRule
import Theorems.hex_29.hex_bb.Thm_PI_RL_W_hdHom
import Theorems.hex_4b.hex_35.Thm_PI_RL_W_keyCov
import Theorems.hex_94.hex_6e.Thm_PI_RL_W_rowLetter_of
import Theorems.hex_eb.hex_8a.Thm_PI_RL_W_vecX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.RowLetter :=
  PI.RL.W.rowLetter_of PI.RL.W.chainRule PI.RL.W.vecX PI.RL.W.keyCov PI.RL.W.hdHom
