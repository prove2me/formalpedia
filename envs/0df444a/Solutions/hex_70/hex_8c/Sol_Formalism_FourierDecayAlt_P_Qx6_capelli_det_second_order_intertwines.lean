-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.capelli_det_second_order_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:06.64493+00:00
-- url     : https://prove2.me/submissions/9e0948e6-1ebf-4fe8-8e9a-aecd46ee6294

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_c4.hex_03.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generators_gl_relations
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_d3.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx6_isBorder0
import Theorems.hex_75.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_keep_qminor
import Theorems.hex_b0.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_preserves_left_space
import Theorems.hex_e9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_minor
import Theorems.hex_b2.hex_cc.Thm_Formalism_FourierDecayAlt_P_Qx6_int_we
import Theorems.hex_9a.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx6_int_sx
import Theorems.hex_7c.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx6_int_se
import Theorems.hex_a8.hex_d3.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_toJ
import Theorems.hex_5a.hex_67.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mulJ
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_cf.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_intMul
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_42.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_intJ_eig
import Theorems.hex_82.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_intJ_zero_right
import Theorems.hex_30.hex_34.Thm_Formalism_FourierDecayAlt_P_Qx6_intJ_zero_left
import Theorems.hex_fd.hex_7a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_borderFull__1fa530123169
import Theorems.hex_e1.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_mem_left_space
import Theorems.hex_78.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ex
import Theorems.hex_81.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ws
import Theorems.hex_bc.hex_b6.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_es
import Theorems.hex_14.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx6_int_Tee
import Theorems.hex_f2.hex_3f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_Tss
import Theorems.hex_63.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx6_int_C
import Theorems.hex_58.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_eval_two_removed_term_on_level
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
include hz hz' hl hr
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hB : BorderFull) (u : ℂ) :
    IntJ (rho E R.w l hD.1) (VLeft z l.castSucc hD.1) (J0 hD.1 hJ)
      (qminor (E0 E l.castSucc hD.1) (bE (e0 k l) (bS (v0 k l) (es0 k l))) (bE (e0 k l) (bS (v0 k l) (es0 k l))) u)
      (capelliDetSecondFactorOrder E l hD.1 z z' u) := by
  rw [borderFull' hB (level_generators_gl_relations R.gl l.castSucc hD.1) (isBorder0 k l) u]
  have hJ0 := restricted_function_mem_left_space hD hJ hl
  have t1 := (((int_Tss R.w R.ep R.rt hD (u - (mdim k r l.succ : ℂ) - 1)).mul (int_C R.w R.ep R.q hD (u - 1))).mul
    (int_Tee R.w R.ep R.rt hD u)).toJ hJ0
  have t2 := IntJ.sum Finset.univ fun (w : Fin (mdim k r l.succ)) _ => IntJ.sum Finset.univ
    fun (x : Fin (mdim k r l.succ)) _ => IntJ.intMul ((((int_sx R.w R.ep R.rl hz hD x).mul
      (int_minor R.w R.ep R.q hD (skip1 w) (skip1 x) (u - 1))).mul (int_Tee R.w R.ep R.rt hD u)).mulJ
      (intJ_eig hJ0 (eig_ws R.rr hz' hD.1 hJ hr w))) ((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)))
  have t3 := IntJ.sum Finset.univ fun (w : Fin (mdim k r l.succ)) _ => IntJ.sum Finset.univ
    fun (x : Fin (mdim k r l.succ)) _ => IntJ.intMul ((((int_Tss R.w R.ep R.rt hD (u - (mdim k r l.succ : ℂ) - 1)).mul
      (int_we R.w R.ep R.rl hz hD w)).mul (int_minor R.w R.ep R.q hD (skip1 w) (skip1 x) (u - 2))).mulJ
      (intJ_eig hJ0 (eig_ex R.rr hz' hD.1 hJ hr x))) ((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)))
  have t4 := eval_two_removed_term_on_level R hz hz' hD hJ hl hr u
  have t5 := IntJ.intMul (intJ_zero_left hJ0 (int_se R.w R.ep R.rl hz hD)
    (keep_qminor _ _ (level_generator_preserves_left_space R.ep hD) (bE (e0 k l) (v0 k l)) (bS (v0 k l) (es0 k l)) (u - 1)))
    ((-1 : ℤ) ^ (mdim k r l.succ + 1))
  have t6 := IntJ.sum (ρ := rho E R.w l hD.1) (VL := VLeft z l.castSucc hD.1) (J₀ := J0 hD.1 hJ) Finset.univ
    fun (w : Fin (mdim k r l.succ)) _ => IntJ.intMul (intJ_zero_right
      (T := E0 E l.castSucc hD.1 (v0 k l w) (e0 k l) * qminor (E0 E l.castSucc hD.1)
        (Fin.snoc (α := fun _ => Fin (mdim k r l.castSucc)) (v0 k l ∘ skip1 w) (es0 k l) ∘ Fin.cast (by
                have := w.isLt; omega)) (v0 k l) (u - 1)) (eig_es R.rr hz' hD.1 hJ hr))
      ((-1 : ℤ) ^ ((w : ℕ) + 1 + mdim k r l.succ))
  have h := ((((t1.sub t2).sub t3).sub t4).add t5).add t6
  simpa only [smul_zero, Finset.sum_const_zero, add_zero, capelliDetSecondFactorOrder, scaledRowVectorOperator, scaledColumnVectorOperator] using h
end Formalism.FourierDecayAlt.P.Qx6
