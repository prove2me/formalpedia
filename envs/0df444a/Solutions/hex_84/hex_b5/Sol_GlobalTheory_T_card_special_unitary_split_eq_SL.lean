-- Prove2me | solution 1 for GlobalTheory.T.card_special_unitary_split_eq_SL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:23:04.278168+00:00
-- url     : https://prove2.me/submissions/0b246d14-305d-40dd-a437-afda15431927

import Mathlib
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSLStatement
import Theorems.hex_12.hex_19.Thm_GlobalTheory_TamOne_card_suMat_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), Unr E → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ¬ (extIdeal (E := E) v).IsPrime → Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) = Nat.card (Matrix.SpecialLinearGroup (Fin r) (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal)) := by
  first | exact @GlobalTheory.TamOne.card_suMat_split | exact GlobalTheory.TamOne.card_suMat_split | (intros; apply GlobalTheory.TamOne.card_suMat_split <;> assumption)
end _root_.GlobalTheory.T
