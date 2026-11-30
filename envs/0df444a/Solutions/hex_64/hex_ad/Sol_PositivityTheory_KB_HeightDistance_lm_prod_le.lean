-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:13:58.38777+00:00
-- url     : https://prove2.me/submissions/4f4344da-1fc3-4405-862f-39530ac92edb

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Theorems.hex_a4.hex_15.Thm_PositivityTheory_KB_HeightDistance_smul_mem_Ry
import Theorems.hex_10.hex_0e.Thm_PositivityTheory_KB_HeightDistance_det_smul_hB
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_04.hex_cb.Thm_PositivityTheory_KB_HeightDistance_lm_iv_pos
import Theorems.hex_33.hex_a7.Thm_PositivityTheory_KB_HeightDistance_lm_tp_pos
import Theorems.hex_8c.hex_97.Thm_UpperTheory_V_KT_detlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (hN : 1 ≤ N) (x : Gp L N) :
    lm (iv x) * lm (tp x) ≤ max 1 ((I0 L N : ℝ) ^ 2) := by
  have ha := lm_iv_pos hN x
  have hb := lm_tp_pos hN x
  have h1 := detlow L N _ (smul_mem_Ry (iv x) ha)
  have h2 := detlow L N _ (smul_mem_Ry (tp x) hb)
  simp only [det_smul_hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← pow_mul] at h1 h2
  have hP : (∏ w, ‖(iv x w).det‖ ^ 2) * ∏ w, ‖(tp x w).det‖ ^ 2 = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    show ‖(((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det‖ ^ 2 *
      ‖((x w : Matrix (Fin N) (Fin N) ℂ)ᵀ).det‖ ^ 2 = 1
    rw [Matrix.det_transpose, ← mul_pow, ← norm_mul, ← Matrix.det_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.det_one, norm_one, one_pow]
  have hr : 0 < Fintype.card (InfinitePlace L) := Fintype.card_pos
  have hk0 : N * Fintype.card (InfinitePlace L) ≠ 0 := Nat.mul_ne_zero (by omega) hr.ne'
  generalize N * Fintype.card (InfinitePlace L) = k at h1 h2 hk0
  have hprod := one_le_mul_of_one_le_of_one_le h1 h2
  have key : 1 ≤ (I0 L N : ℝ) ^ 2 * ((lm (iv x) * lm (tp x)) ^ k)⁻¹ := by
    refine le_of_le_of_eq hprod ?_
    rw [mul_pow, mul_inv, ← inv_pow, ← inv_pow]
    linear_combination ((I0 L N : ℝ) ^ 2 * (lm (iv x))⁻¹ ^ k * (lm (tp x))⁻¹ ^ k) * hP
  rw [le_mul_inv_iff₀ (by positivity), one_mul] at key
  rcases le_or_gt (lm (iv x) * lm (tp x)) 1 with hab | hab
  · exact le_max_of_le_left hab
  · exact le_max_of_le_right ((le_self_pow₀ hab.le hk0).trans key)
end PositivityTheory.KB.HeightDistance
