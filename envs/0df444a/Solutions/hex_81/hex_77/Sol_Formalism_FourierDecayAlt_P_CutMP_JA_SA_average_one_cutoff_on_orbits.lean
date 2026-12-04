-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.average_one_cutoff_on_orbits
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:53:45.638775+00:00
-- url     : https://prove2.me/submissions/e5209dd9-740c-4fd0-928e-27af43b357ba

import Definitions.hex_db.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExhAll
import Definitions.hex_06.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACSmooth
import Definitions.hex_0e.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLSAExh
import Theorems.hex_82.hex_99.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_avgCutoff_of_smooth
import Theorems.hex_43.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_smoothness_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem solution : Formalism.FourierDecayAlt.P.JFxI.AvgCutoff := by
  exact Formalism.FourierDecayAlt.P.CutMP.JA.SA.avgCutoff_of_smooth (Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_smoothness_holds)
