-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.evaluation_bordered_minor_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:21:29.123226+00:00
-- url     : https://prove2.me/submissions/7033c5ac-f5f2-4f14-a248-ba0800bdc18e

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_f9.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_base_index_ne_first_index
import Theorems.hex_29.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_quantum_minor_border_expansion_first
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_cf.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_intMul
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_5a.hex_67.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mulJ
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_a8.hex_d3.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_toJ
import Theorems.hex_78.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ex
import Theorems.hex_42.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_intJ_eig
import Theorems.hex_14.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx6_int_Tee
import Theorems.hex_e9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_minor
import Theorems.hex_b2.hex_cc.Thm_Formalism_FourierDecayAlt_P_Qx6_int_we
import Theorems.hex_c4.hex_03.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generators_gl_relations
import Theorems.hex_e1.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_mem_left_space


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
include hz hz' hl hr
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution {m : ℕ} (f b : Fin m → Fin (mdim k r l.succ)) (u : ℂ) :
    IntJ (rho E R.w l hD.1) (VLeft z l.castSucc hD.1) (J0 hD.1 hJ)
      (qminor (E0 E l.castSucc hD.1) (bE (e0 k l) (v0 k l ∘ f)) (bE (e0 k l) (v0 k l ∘ b)) u)
      (borderedMinorImage E l hD.1 z z' f b u) := by
  rw [quantum_minor_border_expansion_first _ (e0 k l) (v0 k l ∘ f) (v0 k l ∘ b) (level_generators_gl_relations R.gl l.castSucc hD.1) (fun _ => base_index_ne_first_index l _)
    (fun _ => base_index_ne_first_index l _) u]
  have hJ0 := restricted_function_mem_left_space hD hJ hl
  refine IntJ.sub (((int_Tee R.w R.ep R.rt hD u).mul (int_minor R.w R.ep R.q hD f b (u - 1))).toJ hJ0)
    (IntJ.sum _ fun w _ => IntJ.sum _ fun x _ => IntJ.intMul ?_ _)
  exact ((int_we R.w R.ep R.rl hz hD (f w)).mul
    (int_minor R.w R.ep R.q hD (f ∘ skip1 w) (b ∘ skip1 x) (u - 2))).mulJ
    (intJ_eig hJ0 (eig_ex R.rr hz' hD.1 hJ hr (b x)))
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
