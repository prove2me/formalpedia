-- Prove2me | solution 1 for GlobalTheory.FlagPoly.dom_of_mem_wallSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:44.133641+00:00
-- url     : https://prove2.me/submissions/7f88a5aa-5745-431d-8bf1-c42261f93373

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
variable {ι : Type} {N : ℕ}
namespace GlobalTheory.FlagPoly
theorem _root_.solution (j : ℕ) (τ₀ : ι) {c : ℝ} (hc : 0 ≤ c) {lam : ι → Fin N → ℝ}
    (h : lam ∈ wallSet (N := N) j τ₀ c) : Dom lam := by
  intro τ
  have step : ∀ a b : Fin N, (b : ℕ) = a + 1 → lam τ b ≤ lam τ a := by
    intro a b hab
    by_cases hw : τ = τ₀ ∧ (b : ℕ) = j
    · obtain ⟨rfl, hb⟩ := hw
      exact (h.2.1 a b hab hb).ge
    · have := h.2.2 τ a b hab hw
      linarith
  have key : ∀ (k : ℕ) (a b : Fin N), (b : ℕ) = a + k → lam τ b ≤ lam τ a := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      have : b = a := Fin.ext (by simpa using hab)
      rw [this]
    | succ k ih =>
      intro a b hab
      have hb := b.2
      exact (step ⟨a + k, by omega⟩ b (by simp; omega)).trans (ih a ⟨a + k, by omega⟩ rfl)
  intro a b hab
  exact key (b - a) a b (by have : (a : ℕ) ≤ b := hab; omega)
end GlobalTheory.FlagPoly
