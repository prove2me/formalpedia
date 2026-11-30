-- Prove2me | solution 1 for GlobalTheory.HatNF.LetterEntries.bounded_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:37:32.323168+00:00
-- url     : https://prove2.me/submissions/17a8e173-bded-4526-a92b-a6b4fbc59cd6

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactorsStatement
import Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpanStatement
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordMDecompositionSelfAdjointStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LetterColMemNormalFormProductSpan
import Theorems.hex_c9.hex_ba.Thm_GlobalTheory_HatNF_LetterEntries_gen_mem
import Theorems.hex_09.hex_22.Thm_GlobalTheory_HatNF_LetterEntries_bounded_induction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.LetterEntries
open Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
omit [StarModule ℂ A]
namespace GlobalTheory.HatNF.LetterEntries
theorem _root_.solution (d : Q.NFData P A) {T : Set A} {E b X : A} (hE : E ∈ nfSpan d ∅ 0 0 0) (hb : b ∈ bmon d)
    (hX : X ∈ T) : E * (b * d.L.Di * X) ∈ nfSpan d T 1 0 1 := by
  refine bounded_induction d ((nfSpan d T 1 0 1).comap (LinearMap.mulRight ℂ (b * d.L.Di * X))) ?_ hE
  intro c hc
  have := gen_mem d (mul_mem hc hb) hX
  simpa [mul_assoc] using this
end GlobalTheory.HatNF.LetterEntries
