-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.mem_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:49.745282+00:00
-- url     : https://prove2.me/submissions/47c9ab75-2fd7-4516-a151-93d445308c06

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors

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
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
variable {P : M.Par} (d : Q.NFData P A)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution {b X : A} (hb : b ∈ bmon d) (hX : X ∈ hats d.L) : b * d.L.Di * X ∈ nfSpan d (hats d.L) 1 0 1 := by
  unfold nfSpan
  exact Submodule.subset_span ⟨b, hb, [X], rfl, by simpa using hX, by simp⟩
end GlobalTheory.HatNF.Den
