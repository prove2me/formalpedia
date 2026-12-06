-- Prove2me | solution 2 for GlobalTheory.FlagAnti.anti_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:17.861009+00:00
-- url     : https://prove2.me/submissions/d97c4de1-104a-45be-86c1-3f3ae8a62b00

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_ea.hex_75.Thm_GlobalTheory_FlagAnti_swapAt_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
namespace GlobalTheory.FlagAnti
theorem _root_.solution (L : Pol ι N →ₗ[ℝ] ℝ)
    {k : ℕ} (hL : ∀ (τ : ι) (a b : Fin N), (b : ℕ) = a + 1 → ∀ P : Pol ι N, P.IsHomogeneous k →
      L (rename (swapAt τ a b) P) = -L P)
    (τ : ι) {a c : Fin N} (hac : a < c) (P : Pol ι N) (hP : P.IsHomogeneous k) :
    L (rename (swapAt τ a c) P) = -L P := by
  obtain ⟨d, hd⟩ : ∃ d, (c : ℕ) = a + 1 + d := ⟨c - (a + 1), by have := Fin.lt_def.1 hac; omega⟩
  clear hac
  induction d generalizing c P with
  | zero => exact hL τ a c (by omega) P hP
  | succ d ih =>
    let b : Fin N := ⟨a + 1 + d, by omega⟩
    have hb : (b : ℕ) = a + 1 + d := rfl
    have hab : a ≠ b := fun h => by rw [← h] at hb; omega
    have hac : a ≠ c := fun h => by rw [← h] at hd; omega
    have hbc : (c : ℕ) = b + 1 := by omega
    rw [← swapAt_conj τ hab hac, ← rename_rename, ← rename_rename,
      hL τ b c hbc _ ((hP.rename_isHomogeneous).rename_isHomogeneous), ih (c := b) _ (hP.rename_isHomogeneous) hb,
      hL τ b c hbc _ hP, neg_neg]
end GlobalTheory.FlagAnti
