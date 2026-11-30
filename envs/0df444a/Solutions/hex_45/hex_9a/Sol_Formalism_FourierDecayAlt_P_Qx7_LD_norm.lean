-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.LD_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:12:27.08528+00:00
-- url     : https://prove2.me/submissions/51824436-16d9-4b43-bd19-1b01c2cafbb4

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_1c.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx7_cpow_norm_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
theorem _root_.solution (γ : ℂ) {c : ℂ} (hc : c ≠ 0) : LD (fun x => ((‖x‖ : ℝ) : ℂ) ^ (2 * γ)) c γ γ := by
  have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  have h1 : HasFDerivAt (fun x : ℂ => ‖x‖ ^ 2) (2 • (innerSL ℝ c)) c := (hasStrictFDerivAt_norm_sq c).hasFDerivAt
  have h2 := h1.log hn
  have h3 : HasFDerivAt (fun x : ℂ => ((Real.log (‖x‖ ^ 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((‖c‖ ^ 2)⁻¹ • (2 • (innerSL ℝ c)))) c :=
    (Complex.ofRealCLM.hasFDerivAt (x := Real.log (‖c‖ ^ 2))).comp c h2
  have h4a : HasFDerivAt (fun x : ℂ => γ * ((Real.log (‖x‖ ^ 2) : ℝ) : ℂ))
      (γ • (Complex.ofRealCLM.comp ((‖c‖ ^ 2)⁻¹ • (2 • (innerSL ℝ c))))) c := h3.const_mul γ
  have h4 := h4a.cexp
  have hev : (fun x : ℂ => ((‖x‖ : ℝ) : ℂ) ^ (2 * γ)) =ᶠ[nhds c]
      fun x : ℂ => Complex.exp (γ * ((Real.log (‖x‖ ^ 2) : ℝ) : ℂ)) := by
    filter_upwards [isOpen_ne.mem_nhds hc] with x hx
    exact cpow_norm_eq γ hx
  have h5 := h4.congr_of_eventuallyEq hev
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have e1 : ((‖c‖ : ℝ) : ℂ) ^ 2 = c * star c := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have e2 : ((2 * (inner ℝ c x : ℝ) : ℝ) : ℂ) = star c * x + c * star x := by
    rw [Complex.inner, Complex.star_def]
    have := Complex.add_conj (x * (starRingEnd ℂ) c)
    rw [map_mul, Complex.conj_conj] at this
    rw [← this]
    ring
  have hsc : star c ≠ 0 := star_ne_zero.2 hc
  simp only [logD_apply, cpow_norm_eq γ hc, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, innerSL_apply_apply, Complex.ofRealCLM_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have e3 : (((‖c‖ ^ 2)⁻¹ * (2 * (inner ℝ c x : ℝ)) : ℝ) : ℂ) = 1 / c * x + 1 / star c * star x := by
    rw [Complex.ofReal_mul, e2, Complex.ofReal_inv, Complex.ofReal_pow, e1]
    field_simp
  rw [e3]; ring
end Formalism.FourierDecayAlt.P.Qx7
