-- Prove2me | solution 1 for GlobalTheory.GaussSubst.gaussAbs_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:56:09.570567+00:00
-- url     : https://prove2.me/submissions/57a1cee9-3b1b-4718-b1c3-88a1025e406a

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Theorems.hex_21.hex_66.Thm_GlobalTheory_GaussSubst_gaussAbs_nonneg
import Theorems.hex_54.hex_be.Thm_ReciprocityTheory_MultiplicativeHeights_coeff_le_gauss_abs
import Theorems.hex_88.hex_f3.Thm_ReciprocityTheory_MultiplicativeHeights_finite_place_sum_le
import Theorems.hex_0e.hex_76.Thm_ReciprocityTheory_MultiplicativeHeights_gauss_abs_le_of_coeff_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial
open GlobalTheory GlobalTheory.GaussSubst
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
namespace GlobalTheory.GaussSubst
theorem _root_.solution {τ : Type} (f g : MvPolynomial τ E) :
    ReciprocityTheory.MultiplicativeHeights.gaussAbs v (f * g) ≤ ReciprocityTheory.MultiplicativeHeights.gaussAbs v f * ReciprocityTheory.MultiplicativeHeights.gaussAbs v g := by
  classical
  have hf := gaussAbs_nonneg v f
  have hg := gaussAbs_nonneg v g
  refine ReciprocityTheory.MultiplicativeHeights.gauss_abs_le_of_coeff_le v _ (mul_nonneg hf hg) fun u => ?_
  rw [MvPolynomial.coeff_mul]
  refine ReciprocityTheory.MultiplicativeHeights.finite_place_sum_le v _ _ (mul_nonneg hf hg) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (ReciprocityTheory.MultiplicativeHeights.coeff_le_gauss_abs v f _) (ReciprocityTheory.MultiplicativeHeights.coeff_le_gauss_abs v g _)
    (apply_nonneg v _) hf
end GlobalTheory.GaussSubst
