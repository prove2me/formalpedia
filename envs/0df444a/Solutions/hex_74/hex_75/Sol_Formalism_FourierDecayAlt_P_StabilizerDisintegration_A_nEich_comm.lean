-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.nEich_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:35.612405+00:00
-- url     : https://prove2.me/submissions/5fae0004-ac2d-4458-aa02-bb1375434626

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_06.hex_e2.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mat_ext_mulVec
import Theorems.hex_58.hex_43.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_fix_X
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_39.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_m0_mulVec_invariant
import Theorems.hex_86.hex_53.Thm_Formalism_FourierDecayAlt_P_HermitianXiVector_nEich_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {h : B.Mat k r} (hh : h ∈ UWset k r z) (ξ : Fin r → ℂ) :
    h * C2.nEich k r z ξ = C2.nEich k r z ξ * h := by
  obtain ⟨hU, hfix, hZ⟩ := hh
  have hX : h *ᵥ C2.xiV k r ξ = C2.xiV k r ξ := fix_X (fun a => (hfix a).1) ξ
  have e1 : ∀ x, herm (Hpk k r) (h *ᵥ x) z = herm (Hpk k r) x z := by
    intro x
    conv_lhs => rw [← hZ]
    exact herm_m0_mulVec_invariant h hU x z
  have e2 : ∀ x, herm (Hpk k r) (h *ᵥ x) (C2.xiV k r ξ) = herm (Hpk k r) x (C2.xiV k r ξ) := by
    intro x
    conv_lhs => rw [← hX]
    exact herm_m0_mulVec_invariant h hU x _
  apply mat_ext_mulVec
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, HermitianXiVector.nEich_apply, HermitianXiVector.nEich_apply, e1, e2]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX, hZ]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
