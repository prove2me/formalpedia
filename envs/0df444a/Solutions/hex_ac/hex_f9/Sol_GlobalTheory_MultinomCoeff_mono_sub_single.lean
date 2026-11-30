-- Prove2me | solution 1 for GlobalTheory.MultinomCoeff.mono_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:16.439325+00:00
-- url     : https://prove2.me/submissions/148ef576-5d8a-4feb-9dbf-4826011c945e

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
import Theorems.hex_09.hex_78.Thm_GlobalTheory_MultinomCoeff_mono_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff
namespace GlobalTheory.MultinomCoeff
theorem _root_.solution {σ : Type} [DecidableEq σ] (T : Finset σ) (s : σ) (hs : s ∈ T) :
    mono T - Finsupp.single s 1 = mono (T.erase s) := by
  ext x
  rw [Finsupp.tsub_apply, mono_apply, mono_apply, Finsupp.single_apply]
  by_cases hx : x = s
  · subst hx; simp [hs]
  · simp [Finset.mem_erase, hx, Ne.symm hx]
end GlobalTheory.MultinomCoeff
