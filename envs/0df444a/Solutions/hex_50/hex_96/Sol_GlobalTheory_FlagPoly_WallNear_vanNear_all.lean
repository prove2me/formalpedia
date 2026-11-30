-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallNear.vanNear_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:28:55.59423+00:00
-- url     : https://prove2.me/submissions/0c264da0-6101-4173-997d-97c1fbd4de35

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
import Theorems.hex_ed.hex_9b.Thm_GlobalTheory_FlagPoly_WallNear_vanNear_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallNear
theorem _root_.solution {j : ℕ} (hj : 1 ≤ j) (hjN : j < N) {P : Pol ι N} (hP : AntiL j P) (τ : ι)
    (h : VanNear P τ ⟨j - 1, by omega⟩ ⟨j, hjN⟩) (a b : Fin N) (ha : (a : ℕ) < j)
    (hb : j ≤ (b : ℕ)) : VanNear P τ a b := by
  have h1 : ∀ k (a : Fin N), (a : ℕ) + k + 1 = j → VanNear P τ a ⟨j, hjN⟩ := by
    intro k
    induction k with
    | zero =>
      intro a ha
      have : a = ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact h
    | succ k ih =>
      intro a ha
      have := vanNear_swap a ⟨a + 1, by omega⟩ (hP τ _ _ rfl (by simp; omega))
        (ih ⟨a + 1, by omega⟩ (by simp; omega))
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)] at this
  have h2 : ∀ k (b : Fin N), (b : ℕ) = j + k → VanNear P τ a b := by
    intro k
    induction k with
    | zero =>
      intro b hb
      have : b = ⟨j, hjN⟩ := Fin.ext (by simpa using hb)
      rw [this]; exact h1 (j - 1 - a) a (by omega)
    | succ k ih =>
      intro b hb
      have hlt := b.isLt
      have := vanNear_swap ⟨j + k, by omega⟩ b (hP τ _ _ (by simp; omega) (by omega))
        (ih ⟨j + k, by omega⟩ rfl)
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)] at this
  exact h2 (b - j) b (by omega)
end GlobalTheory.FlagPoly.WallNear
