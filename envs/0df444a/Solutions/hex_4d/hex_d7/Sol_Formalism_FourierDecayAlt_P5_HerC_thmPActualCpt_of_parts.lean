-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.thmPActualCpt_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:01.812463+00:00
-- url     : https://prove2.me/submissions/3ab19076-9b22-4a2b-b68d-53c337a67933

import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_ed.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFAllOfTop
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Theorems.hex_f6.hex_40.Thm_Formalism_FourierDecayAlt_P5_HerC_thmPActualCpt_of_herClassesCpt
import Theorems.hex_d5.hex_b9.Thm_Formalism_FourierDecayAlt_P5_HerC_herClassesCpt_of_parts
import Theorems.hex_73.hex_b0.Thm_Formalism_FourierDecayAlt_P5_waveCommQQAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (hT : HerCptTopAll) (hSF : StepFormCptAll) : ThmPActualCpt :=
  thmPActualCpt_of_herClassesCpt (herClassesCpt_of_parts hT hSF) waveCommQQAll
end Formalism.FourierDecayAlt.P5.HerC
