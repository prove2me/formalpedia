-- Prove2me | solution 1 for GlobalTheory.FlagAnti.rename_swapAt_monomial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:19.465271+00:00
-- url     : https://prove2.me/submissions/04fe8c8c-6520-4d42-a70f-db8b03bf114b

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_8b.hex_56.Thm_GlobalTheory_FlagAnti_swapAt_swapAt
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
theorem solution (τ : ι) {a b : Fin N} {m : (ι × Fin N) →₀ ℕ} (h : m (τ, a) = m (τ, b)) (r : ℝ) :
    rename (swapAt τ a b) (monomial m r) = monomial m r := by
  have inj : Function.Injective (swapAt τ a b) :=
    Function.LeftInverse.injective (g := swapAt τ a b) (swapAt_swapAt τ a b)
  suffices hm : m.mapDomain (swapAt τ a b) = m by rw [rename_monomial, hm]
  ext x
  rw [← swapAt_swapAt τ a b x, Finsupp.mapDomain_apply inj, swapAt_swapAt]
  rcases x with ⟨σ, i⟩
  by_cases hσ : σ = τ
  · subst hσ
    by_cases ha : i = a
    · subst ha; simp [swapAt, h]
    · by_cases hb : i = b
      · subst hb; simp [swapAt, h]
      · simp [swapAt, Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [swapAt, hσ]
