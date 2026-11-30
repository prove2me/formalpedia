-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.coef_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:29.553715+00:00
-- url     : https://prove2.me/submissions/3e1df07a-ea91-41fb-a50c-4e80d8322340

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_3f.hex_7e.Thm_GlobalTheory_FlagPoly_WallDiv_coef_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {j : ℕ} {c : ι × Fin N → ℝ} (h : AntiL j (delPol ι N * ∑ x, c x • X x))
    (τ : ι) (a : Fin N) : ∀ (k : ℕ) (b : Fin N), (b : ℕ) = a + k → ¬ ((a : ℕ) < j ∧ j ≤ (b : ℕ)) →
      c (τ, a) = c (τ, b) := by
  intro k
  induction k with
  | zero => intro b hb _; rw [show b = a from Fin.ext hb]
  | succ k ih =>
    intro b hb hj
    have hbN := b.isLt
    set d : Fin N := ⟨a + k, by omega⟩ with hd
    have hdv : (d : ℕ) = a + k := rfl
    rw [ih d hdv (by omega)]
    exact coef_step h τ d b (by omega) (by omega)
end GlobalTheory.FlagPoly.WallDiv
