-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.chart_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:45:27.163375+00:00
-- url     : https://prove2.me/submissions/d1a9f9c9-45ac-4b35-abf1-e0e12c053300

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Theorems.hex_9e.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBI_ms_neg
import Theorems.hex_fd.hex_76.Thm_Formalism_FourierDecayAlt_P_PBI_ms_csmul
import Theorems.hex_ba.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBI_ms_ofMt
import Theorems.hex_57.hex_08.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rn
import Theorems.hex_ec.hex_b6.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rn_inv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_18.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_add
import Theorems.hex_54.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_conjT
import Theorems.hex_93.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_const
import Theorems.hex_09.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_inv
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_3d.hex_c5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_sub
import Theorems.hex_c3.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_submatrix
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (y₀ : Mt k (j + ρ)) (h₀ : (bk31 (Matrix.of y₀)).det ≠ 0) :
    ContDiffAt ℝ ∞' (chart (k := k) (j := j) (ρ := ρ)) y₀ := by
  have hM := ms_ofMt (k := k) (j := j + ρ) y₀
  have h11 : MS (fun y : Mt k (j + ρ) => bk11 (Matrix.of y)) y₀ := ms_submatrix hM _ _
  have h21 : MS (fun y : Mt k (j + ρ) => bk21 (Matrix.of y)) y₀ := ms_submatrix hM _ _
  have h31 : MS (fun y : Mt k (j + ρ) => bk31 (Matrix.of y)) y₀ := ms_submatrix hM _ _
  have h32 : MS (fun y : Mt k (j + ρ) => bk32 (Matrix.of y)) y₀ := ms_submatrix hM _ _
  have h33 : MS (fun y : Mt k (j + ρ) => bk33 (Matrix.of y)) y₀ := ms_submatrix hM _ _
  have hinv : MS (fun y : Mt k (j + ρ) => (bk31 (Matrix.of y))⁻¹) y₀ := ms_inv h31 h₀
  have hC : MS (fun y : Mt k (j + ρ) => chC (Matrix.of y)) y₀ := ms_neg (ms_mul h21 hinv)
  have hS : MS (fun y : Mt k (j + ρ) => chS (Matrix.of y)) y₀ :=
    ms_add (ms_mul (ms_const _) (ms_sub (ms_mul (ms_neg (ms_mul (ms_mul (ms_const _) (ms_conjT hC))
      (ms_const _))) hC) (ms_mul h11 hinv))) (ms_csmul _ (ms_mul (ms_mul (ms_conjT hC) (ms_const _)) hC))
  have hC' : MS (fun y : Mt k (j + ρ) => chC' (Matrix.of y)) y₀ :=
    ms_neg (ms_mul (ms_mul (ms_const _) (ms_conjT (ms_mul hinv h32))) (ms_const _))
  have hS' : MS (fun y : Mt k (j + ρ) => chS' (Matrix.of y)) y₀ :=
    ms_add (ms_mul (ms_const _) (ms_mul hinv h33)) (ms_csmul _ (ms_mul (ms_mul (ms_conjT hC') (ms_const _)) hC'))
  have hZ : MS (fun y : Mt k (j + ρ) => chZ (Matrix.of y)) y₀ := ms_mul (ms_const _) h31
  have hMu : MS (fun y : Mt k (j + ρ) => chMu (Matrix.of y)) y₀ :=
    ms_submatrix (ms_mul (ms_mul (ms_rn hC hS) hM) (ms_rn_inv hC' hS')) _ _
  have hX : ∀ {Cf : Mt k (j + ρ) → Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ}
      {Sf : Mt k (j + ρ) → Matrix (Fin j) (Fin j) ℂ}, MS Cf y₀ → MS Sf y₀ →
      ContDiffAt ℝ ∞' (fun y => ((Matrix.of.symm (Cf y), skewCoords (Sf y)) : RC k j ρ)) y₀ := by
    intro Cf Sf hCf hSf
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
    · exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun a => by simpa using hCf i a
    · exact contDiffAt_pi.2 fun q => by simpa [skewCoords] using hSf q.1.1 q.1.2
    · exact contDiffAt_pi.2 fun i => by
        have h := (Complex.imCLM.contDiff (n := ∞')).contDiffAt.comp _ (hSf i i)
        simp only [Function.comp_def, Complex.imCLM_apply] at h
        simpa [skewCoords] using h
  refine ContDiffAt.prodMk (ContDiffAt.prodMk (hX hC hS) (hX hC' hS')) (ContDiffAt.prodMk ?_ ?_)
  · exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun a => by simpa using hZ i a
  · exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun a => by simpa using hMu i a
end Formalism.FourierDecayAlt.P.PBI
