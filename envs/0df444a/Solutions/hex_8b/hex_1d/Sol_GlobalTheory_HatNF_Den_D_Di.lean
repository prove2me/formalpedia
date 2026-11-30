-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.D_Di
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:57:45.294798+00:00
-- url     : https://prove2.me/submissions/316dc4e4-e145-4cbe-a62f-d901d76aa04e

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dr_Dri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution : L.D * L.Di = 1 := by
  show L.Dr * L.ζ * (L.ζi * L.Dri) = 1
  rw [mul_assoc, ← mul_assoc L.ζ, L.ζ_ζi, one_mul, Formalism.FourierDecayAlt.P.RuleGD.Dr_Dri]
end GlobalTheory.HatNF.Den
