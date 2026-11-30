-- Prove2me | solution 1 for GlobalTheory.DegVol.UnipConj.of_conjM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:46:32.269788+00:00
-- url     : https://prove2.me/submissions/d6a1aae3-cec1-491c-857a-24f22a7c914f

import Mathlib
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundConjAndMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.UnipConj
variable {k r : ℕ} {ι : Type}
namespace GlobalTheory.DegVol.UnipConj
theorem _root_.solution (a : Mat k r) (x : Mt k r) : Matrix.of (conjM a x) = a * Matrix.of x * a⁻¹ := rfl
end GlobalTheory.DegVol.UnipConj
