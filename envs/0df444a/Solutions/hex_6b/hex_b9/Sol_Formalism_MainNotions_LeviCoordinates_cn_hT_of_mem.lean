-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_hT_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:32.302127+00:00
-- url     : https://prove2.me/submissions/9411a8bf-a127-465e-a392-efb67448474a

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (f n0 j : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 2) :
    cn_hT f n0 j s = s ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / s) :=
  Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) (1 / 2) from ⟨h0, h1⟩) _
end Formalism.MainNotions.LeviCoordinates
