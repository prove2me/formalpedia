-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.cell_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:51.917307+00:00
-- url     : https://prove2.me/submissions/501ddb84-d1a4-46e9-adfb-d98fff7046bd

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_a6.hex_1a.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_es_fix
import Theorems.hex_a7.hex_08.Thm_Formalism_FourierDecayAlt_P_Qx6_reflection_maps_last_to_first_vector
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_e0.hex_bf.Thm_Formalism_FourierDecayAlt_P_Qx3_weyl_cell_mem_unitary
import Theorems.hex_2d.hex_a7.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_weyl_cell_mem_unitary
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh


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
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (l : Fin r) {c : ℂ} (hc : c ≠ 0) {g₁ : Mx k r} (hg₁ : g₁ ∈ Glev k r l.succ) :
    (w1 k r l c * g₁)⁻¹ *ᵥ bvec (eI k r l) = star c • bvec (esI k r l) := by
  have hu : IsUnit (w1 k r l c * g₁).det := by
    rw [Matrix.det_mul]
    exact (WeylGroupFacts.isUnit_of_uh (Qx3.weyl_cell_mem_unitary l hc)).mul (WeylGroupFacts.isUnit_of_uh hg₁.1)
  have hcs : star c ≠ 0 := star_ne_zero.2 hc
  have hv : (w1 k r l c * g₁) *ᵥ (star c • bvec (esI k r l)) = bvec (eI k r l) := by
    rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, cell_es_fix l hg₁, reflection_maps_last_to_first_vector, smul_smul,
      mul_inv_cancel₀ hcs, one_smul]
  rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
end Formalism.FourierDecayAlt.P.Qx6
