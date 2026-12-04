-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rds_mat_prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:18.552067+00:00
-- url     : https://prove2.me/submissions/36b788fb-af46-4a9e-b942-e775a115e679

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_mat_mul_mem
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (l : List (Matrix (Fin 2) (Fin 2) A)) (h : ∀ M ∈ l, ∀ i j, M i j ∈ S) :
    ∀ i j, l.prod i j ∈ S := by
  induction l with
  | nil => intro i j; rw [List.prod_nil, Matrix.one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | cons M l ih =>
    rw [List.prod_cons]
    exact rds_mat_mul_mem S (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
end Formalism.FourierDecayAlt.P.CutSE
