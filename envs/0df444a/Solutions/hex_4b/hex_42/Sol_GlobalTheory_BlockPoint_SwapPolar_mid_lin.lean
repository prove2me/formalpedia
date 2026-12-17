-- Prove2me | solution 1 for GlobalTheory.BlockPoint.SwapPolar.mid_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:51.300489+00:00
-- url     : https://prove2.me/submissions/e6dedd88-ee7c-48b9-90a2-80ad30883f34

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_22.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_BlockPoint_SwapPolar_lin_split
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_BlockPoint_mid_X_left
import Theorems.hex_fc.hex_6e.Thm_GlobalTheory_BlockPoint_mid_X_of_ne
import Theorems.hex_00.hex_8b.Thm_GlobalTheory_BlockPoint_mid_X_right
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SwapPolar
variable {κ : Type} [Fintype κ]
namespace GlobalTheory.BlockPoint.SwapPolar
theorem _root_.solution {x y : κ} (hxy : x ≠ y) (c r : κ → ℝ) (hrx : r x = 0) (hry : r y = 0)
    (hr : ∀ z, z ≠ x → z ≠ y → r z = c z) :
    mid x y (lin c) = C ((c x + c y) / 2) * (X x + X y) + lin r := by
  have hmr : mid x y (lin r) = lin r := by
    rw [lin, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, algHom_C, algebraMap_eq]
    by_cases hx : z = x
    · subst hx; rw [hrx, C_0, zero_mul, zero_mul]
    by_cases hy : z = y
    · subst hy; rw [hry, C_0, zero_mul, zero_mul]
    rw [mid_X_of_ne hx hy]
  rw [lin_split hxy c r hrx hry hr, map_add, map_add, hmr, map_mul, map_mul, algHom_C, algHom_C, algebraMap_eq,
    mid_X_left, mid_X_right, div_eq_mul_one_div (c x + c y), C_mul, C_add]
  ring
end GlobalTheory.BlockPoint.SwapPolar
