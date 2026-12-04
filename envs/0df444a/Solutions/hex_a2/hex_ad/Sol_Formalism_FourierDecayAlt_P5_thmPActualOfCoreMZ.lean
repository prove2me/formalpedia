-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.thmPActualOfCoreMZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:05:53.079993+00:00
-- url     : https://prove2.me/submissions/8a6a9ec9-5a80-45ed-9a3e-7a21f78d4cb9

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
import Theorems.hex_97.hex_f7.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfE
import Theorems.hex_30.hex_8b.Thm_Formalism_FourierDecayAlt_P5_herAnalyticEOfF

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution (hZS : NF.ActualZetaSmooth) (hM : TopDensMeasAll) (hF : HerAnalyticFAll) : ThmPActual :=
  thmPActualOfE hZS (herAnalyticEOfF hM hF)
end Formalism.FourierDecayAlt.P5
