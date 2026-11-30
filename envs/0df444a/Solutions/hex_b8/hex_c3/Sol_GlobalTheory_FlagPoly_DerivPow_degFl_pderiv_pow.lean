-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DerivPow.degFl_pderiv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:19.727273+00:00
-- url     : https://prove2.me/submissions/7fa620c1-70ca-4bdb-a610-e5769bdb0648

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_67.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPower
import Theorems.hex_e3.hex_a0.Thm_GlobalTheory_FlagPoly_DerivPow_pderiv_linRoot
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DerivPow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.DerivPow
theorem _root_.solution (u : ι → Fin N → ℝ) (τ : ι) (i : Fin N) :
    degFl ι N (pderiv (τ, i) (linRoot u ^ (dimFl ι N + 1))) =
      -((dimFl ι N : ℝ) + 1) * flagDeg ι N u * u τ i := by
  have h : pderiv (τ, i) (linRoot u ^ (dimFl ι N + 1)) =
      C (-((dimFl ι N : ℝ) + 1) * u τ i) * linRoot u ^ dimFl ι N := by
    rw [pderiv_pow, pderiv_linRoot]
    simp only [Nat.add_sub_cancel, map_mul, map_neg, map_add, map_natCast, map_one, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [h, PPowSum.degFl_C_mul, flagDeg]
  ring
end GlobalTheory.FlagPoly.DerivPow
