-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateC.integrable_chC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:27.558055+00:00
-- url     : https://prove2.me/submissions/a11be662-b4fa-4a57-bf9c-709dd5403503

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Theorems.hex_5f.hex_99.Thm_GlobalTheory_CompanionTheory_TateC_integrable_mulC_iff
import Theorems.hex_cd.hex_01.Thm_GlobalTheory_CompanionTheory_TateC_measurable_cF
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_CompanionTheory_TateC_norm_cF
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_89.hex_ee.Thm_GroundTheory_LocalField_Abstract_norm_smul
import Theorems.hex_1d.hex_a4.Thm_GroundTheory_LocalField_CongrData_smul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3.K Ad3.K.LC Ad3.K.LC.C
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateC
namespace GlobalTheory.CompanionTheory.TateC
theorem _root_.solution (F : ℂ → ℂ) (n : ℤ) (s : ℂ) (hm : AEStronglyMeasurable F volume)
    (h : Integrable (fun x : ℂ => F x * ((‖x‖ ^ (2 * (s.re - 1)) : ℝ) : ℂ))) :
    Integrable (fun a : ℂˣ => F a * chC n s a) mulC := by
  have key : Integrable (fun x : ℂ => (‖x‖ ^ 2)⁻¹ • (F x * cF n s x)) volume := by
    have hm' : AEStronglyMeasurable (fun x : ℂ => (‖x‖ ^ 2)⁻¹ • (F x * cF n s x)) volume :=
      ((measurable_norm.pow_const 2).inv).aestronglyMeasurable.smul
        (hm.mul (measurable_cF n s).aestronglyMeasurable)
    refine h.mono hm' ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with x hx
    have hx0 : x ≠ 0 := hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hp2 : 0 < ‖x‖ ^ 2 := by positivity
    have hw : ‖x‖ ^ (2 * (s.re - 1)) = (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2) ^ s.re := by
      rw [Real.rpow_mul hpos.le, Real.rpow_two, Real.rpow_sub_one hp2.ne']
      field_simp
    have hnn : 0 ≤ ‖x‖ ^ (2 * (s.re - 1)) := Real.rpow_nonneg hpos.le _
    rw [norm_smul, norm_mul, norm_cF hx0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (by positivity), hw]
    exact le_of_eq (by ring)
  exact (integrable_mulC_iff (fun x => F x * cF n s x)).2 key
end GlobalTheory.CompanionTheory.TateC
