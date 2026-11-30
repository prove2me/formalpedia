-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.word_module_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:57:13.015617+00:00
-- url     : https://prove2.me/submissions/06908768-d2cf-4526-9591-db1726828a34

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_fe.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KroneckerEmbedMulApply
import Definitions.hex_2c.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QEFirstMulSecondEqSwap
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Theorems.hex_08.hex_33.Thm_Formalism_FourierDecayAlt_P_Wd5_wordModule_of
import Theorems.hex_65.hex_8e.Thm_Formalism_FourierDecayAlt_P_word_free_of_unused_positions
import Theorems.hex_ce.hex_26.Thm_Formalism_FourierDecayAlt_P_initial_module_structure
import Theorems.hex_90.hex_f9.Thm_Formalism_FourierDecayAlt_P_letter_module_minus
import Theorems.hex_b4.hex_62.Thm_Formalism_FourierDecayAlt_P_letter_module_plus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Wd.WordModule := Formalism.FourierDecayAlt.P.Wd5.wordModule_of initial_module_structure letter_module_plus letter_module_minus
  word_free_of_unused_positions
end Formalism.FourierDecayAlt.P
