-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.smooth_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:25:37.030271+00:00
-- url     : https://prove2.me/submissions/47c5f012-693c-4139-8525-2d6ed19705aa

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_1c.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx7_cpow_norm_eq
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution (γ : ℂ) (n : ℤ) :
    ContDiffOn ℝ ∞ (fun x : ℂ => ((‖x‖ : ℝ) : ℂ) ^ (2 * γ) * x ^ n) {c | c ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ℂ => Complex.exp (γ * ((Real.log (‖x‖ ^ 2) : ℝ) : ℂ))) {c | c ≠ 0} := by
    refine (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_const.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_))
    exact (contDiff_norm_sq ℝ).contDiffOn.log fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h2 : ContDiffOn ℝ ∞ (fun x : ℂ => ((‖x‖ : ℝ) : ℂ) ^ (2 * γ)) {c | c ≠ 0} :=
    h1.congr fun x hx => cpow_norm_eq γ hx
  have h3 : ContDiffOn ℝ ∞ (fun x : ℂ => x ^ n) {c | c ≠ 0} := by
    rcases n with m | m
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]
      exact (contDiff_id.pow m).contDiffOn
    · simp only [zpow_negSucc]
      exact (contDiff_id.pow (m + 1)).contDiffOn.inv fun x hx => pow_ne_zero _ hx
  exact h2.mul h3
end Formalism.FourierDecayAlt.P.Qx7
