-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.critical_threshold_words
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:09:32.255063+00:00
-- url     : https://prove2.me/submissions/1fbf119e-b2c6-46d1-8ce8-f8b3a6235387

import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_20.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumInvSqLeSub
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Theorems.hex_23.hex_12.Thm_Formalism_FourierDecayAlt_P_Sz5_tcritWords_of
import Theorems.hex_bd.hex_f2.Thm_Formalism_FourierDecayAlt_P_vandermondeWords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Sz.TcritWords := Sz5.tcritWords_of vandermondeWords
end Formalism.FourierDecayAlt.P
