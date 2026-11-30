-- Prove2me | solution 1 for GlobalTheory.TauPeriod.cf_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:04.80323+00:00
-- url     : https://prove2.me/submissions/2783123e-e3dd-49d9-af79-37dc83e1f6ee

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_fourierCoeff_unitCube_translate_of_entire_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution {g : ℕ} (f : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hper : ∀ (i : Fin g) z, f (z + Pi.single i 1) = f z) (n : Fin g → ℤ) (w : Fin g → ℂ) :
    cf (fun z => f (z + w)) n = ex n w * cf f n :=
  GlobalTheory.fourierCoeff_unitCube_translate_of_entire_periodic g f hf hper n w
end GlobalTheory.TauPeriod
