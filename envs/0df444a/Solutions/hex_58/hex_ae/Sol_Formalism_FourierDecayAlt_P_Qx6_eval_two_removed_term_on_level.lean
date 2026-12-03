-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.eval_two_removed_term_on_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:46:36.970837+00:00
-- url     : https://prove2.me/submissions/2139f267-dfba-427c-85f2-b915e13ef394

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_e9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_minor
import Theorems.hex_b2.hex_cc.Thm_Formalism_FourierDecayAlt_P_Qx6_int_we
import Theorems.hex_9a.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx6_int_sx
import Theorems.hex_5a.hex_67.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mulJ
import Theorems.hex_cf.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_intMul
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_76.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_ite
import Theorems.hex_c9.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx6_intertwines_product_of_eigenvalues
import Theorems.hex_e1.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_mem_left_space
import Theorems.hex_78.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ex
import Theorems.hex_81.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ws
import Theorems.hex_70.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_ite
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (u : ℂ) :
    IntJ (rho E R.w l hD.1) (VLeft z l.castSucc hD.1) (J0 hD.1 hJ)
      (∑ w : Fin (mdim k r l.succ), ∑ w' : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ),
        ∑ x' : Fin (mdim k r l.succ),
            if w ≠ w' ∧ x ≠ x' then ((sg2 w w' * sg2 x x' : ℤ) : Module.End ℂ (levData E l.castSucc hD.1).V) *
              (E0 E l.castSucc hD.1 (v0 k l w) (e0 k l) * E0 E l.castSucc hD.1 (es0 k l) (v0 k l x) *
                qminor (E0 E l.castSucc hD.1) (v0 k l ∘ skip2 (min w w') (max w w'))
                  (v0 k l ∘ skip2 (min x x') (max x x')) (u - 2) *
                E0 E l.castSucc hD.1 (e0 k l) (v0 k l x') * E0 E l.castSucc hD.1 (v0 k l w') (es0 k l))
            else 0) (doubleRemovedMinorTerm E l hD.1 z z' u) := by
  have hJ0 := restricted_function_mem_left_space hD hJ hl
  refine IntJ.sum _ fun w _ => IntJ.sum _ fun w' _ => IntJ.sum _ fun x _ => IntJ.sum _ fun x' _ =>
    IntJ.ite (IntJ.intMul ?_ _) _
  rw [mul_assoc _ (E0 E l.castSucc hD.1 (e0 k l) (v0 k l x')) _]
  exact (((int_we R.w R.ep R.rl hz hD w).mul (int_sx R.w R.ep R.rl hz hD x)).mul
    (int_minor R.w R.ep R.q hD _ _ (u - 2))).mulJ
    (intertwines_product_of_eigenvalues hJ0 (eig_ex R.rr hz' hD.1 hJ hr x') (eig_ws R.rr hz' hD.1 hJ hr w'))
end Formalism.FourierDecayAlt.P.Qx6
