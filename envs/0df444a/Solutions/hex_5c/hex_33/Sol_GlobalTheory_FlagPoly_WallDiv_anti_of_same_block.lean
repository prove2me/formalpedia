-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.anti_of_same_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:29.120796+00:00
-- url     : https://prove2.me/submissions/457ef3b6-7eaa-4f4d-a678-6c5b2c7f2b1a

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_11.hex_49.Thm_GlobalTheory_FlagPoly_WallDiv_swapAt_conj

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
theorem _root_.solution {j : ℕ} {P : Pol ι N} (hP : AntiL j P) (τ : ι) (a : Fin N) :
    ∀ (k : ℕ) (b : Fin N), (b : ℕ) = a + k + 1 → ¬ ((a : ℕ) < j ∧ j ≤ (b : ℕ)) →
      rename (swapAt τ a b) P = -P := by
  intro k
  induction k with
  | zero => intro b hb hj; exact hP τ a b hb (by omega)
  | succ k ih =>
    intro b hb hj
    have hbN := b.isLt
    set c : Fin N := ⟨a + k + 1, by omega⟩ with hc
    have hcv : (c : ℕ) = a + k + 1 := rfl
    have h1 := ih c hcv (by omega)
    have h2 := hP τ c b (by omega) (by omega)
    rw [swapAt_conj τ a c b (by intro h; rw [← h] at hcv; omega) (by intro h; rw [← h] at hb; omega),
      ← rename_rename, ← rename_rename, h2, map_neg, h1, neg_neg, h2]
end GlobalTheory.FlagPoly.WallDiv
