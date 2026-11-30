-- Prove2me | solution 1 for GlobalTheory.abs_coeff_le_of_isRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:20.206111+00:00
-- url     : https://prove2.me/submissions/5a6f47bd-eb93-4932-acc9-07b69e54f341

import Mathlib
import Definitions.hex_d9.hex_da.Def_ReciprocityTheory_ReducedBases_ExistsRedOf
import Definitions.hex_a4.hex_6f.Def_ReciprocityTheory_ReducedBases_PrefixProdGeOne
import Definitions.hex_d4.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_IntegralModuleBases_NormGsoSqLeTwoPowMulOfValEqAdd
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReducedBasisOfLinearIndependent
import Theorems.hex_7f.hex_8c.Thm_GlobalTheory_abs_nu_le_of_isRed
import Theorems.hex_08.hex_44.Thm_ReciprocityTheory_ReducedBases_T2_coeff_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module Matrix
open scoped InnerProductSpace TensorProduct MatrixOrder ComplexOrder
open GlobalTheory
open ReciprocityTheory.ReducedBases ReciprocityTheory.ReducedBases.T2 ReciprocityTheory.ChartRestriction.G.AR.IntegralModuleBases
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
namespace GlobalTheory
theorem _root_.solution (b : Fin d → E) (hr : IsRed b) (c : Fin d → ℝ) {N : ℝ} (hN : 0 < N)
    (hmin : ∀ w : Fin d → ℤ, ‖∑ l, c l • b l‖ ^ 2 ≤ ‖∑ l, (c l - N * w l) • b l‖ ^ 2)
    (i : Fin d) : |c i| ≤ C1 d * N := by
  have h := coeff_bound b hr.1 hr.2.1 c (by positivity) (abs_nu_le_of_isRed b hr c hN hmin) i
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  refine h.trans ?_
  rw [C1, mul_assoc, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hd
end GlobalTheory
