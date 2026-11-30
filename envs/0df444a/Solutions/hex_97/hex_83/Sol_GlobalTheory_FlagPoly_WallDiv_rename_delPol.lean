-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.rename_delPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:41.897267+00:00
-- url     : https://prove2.me/submissions/e6acb2f0-5566-48e1-93db-0161a07b3576

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_eq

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
theorem _root_.solution (τ : ι) {a b : Fin N} (hab : a ≠ b) :
    rename (swapAt τ a b) (delPol ι N) = -delPol ι N := by
  rw [delPol_eq, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), ← neg_mul]
  congr 1
  · have := (Equiv.swap a b).prod_Ioi_comp_eq_sign_mul_prod
      (f := fun i k => (X (τ, i) - X (τ, k) : Pol ι N)) (by intro i k; ring)
    rw [Equiv.Perm.sign_swap hab] at this
    simpa [map_prod, swapAt] using this
  · refine Finset.prod_congr rfl fun t ht => ?_
    simp [map_prod, swapAt, (Finset.mem_erase.1 ht).1]
end GlobalTheory.FlagPoly.WallDiv
