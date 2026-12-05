-- Prove2me | solution 1 for GlobalTheory.FlagAnti.swapAt_swapAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:42:02.651892+00:00
-- url     : https://prove2.me/submissions/d7cb0199-2bf3-415d-8ebb-6a1b27cc36d7

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
theorem solution (τ : ι) (a b : Fin N) (x : ι × Fin N) : swapAt τ a b (swapAt τ a b x) = x := by
  rcases x with ⟨t, i⟩
  by_cases h : t = τ
  · subst h; simp [swapAt]
  · simp [swapAt, h]
