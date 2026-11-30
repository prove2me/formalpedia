-- Prove2me | solution 1 for GlobalTheory.ThetaMet.isMetric_chernIsFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:31.574648+00:00
-- url     : https://prove2.me/submissions/65c08a5e-c02d-42a7-b1aa-f727adb5ceac

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvarianceStatement
import Definitions.hex_53.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmoothStatement
import Definitions.hex_40.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplexStatement
import Definitions.hex_5f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivativeStatement
import Definitions.hex_17.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
import Theorems.hex_2e.hex_82.Thm_GlobalTheory_T_chern_flat_of_quadratic_derivative
import Theorems.hex_f5.hex_b4.Thm_GlobalTheory_T_period_quadratic_forms_smooth
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_T_quadratic_form_fderiv_complex
import Theorems.hex_7c.hex_4c.Thm_GlobalTheory_T_theta_factor_norm_invariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
open GlobalTheory GlobalTheory.ThetaMet
namespace GlobalTheory.ThetaMet
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    IsMetric B τ (stdLat g) (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2))
      (fun P : Pt E g => Real.exp (-2 * π * ((fun i => (P.2 i).im) ⬝ᵥ
        ((((τ P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)))) ∧
    ChernIsFlat B τ (fun P : Pt E g => Real.exp (-2 * π * ((fun i => (P.2 i).im) ⬝ᵥ
      ((((τ P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)))) := by
  intro g E _ _ _ B τ hτ
  obtain ⟨hf, hq, hr⟩ := GlobalTheory.T.period_quadratic_forms_smooth hτ
  refine ⟨⟨?_, fun P _ => Real.exp_pos _, fun l _ P hP => ?_⟩,
    GlobalTheory.T.chern_flat_of_quadratic_derivative hτ hf hq hr (GlobalTheory.T.quadratic_form_fderiv_complex hτ)⟩
  · exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hq)
  · exact GlobalTheory.T.theta_factor_norm_invariance (τ P.1) (hτ.2.2 P.1 hP.1) l P.2
end GlobalTheory.ThetaMet
