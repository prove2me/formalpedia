-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.thmPActualOfE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:22:19.889603+00:00
-- url     : https://prove2.me/submissions/392689c4-43c9-4512-b60f-ab33e360aa0c

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
import Theorems.hex_7b.hex_dc.Thm_Formalism_FourierDecayAlt_P5_herAnalyticCOfE
import Theorems.hex_74.hex_39.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfZ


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
theorem _root_.solution (hZS : NF.ActualZetaSmooth) (hE : HerAnalyticEAll) : ThmPActual :=
  thmPActualOfZ hZS (herAnalyticCOfE hE)
end Formalism.FourierDecayAlt.P5
