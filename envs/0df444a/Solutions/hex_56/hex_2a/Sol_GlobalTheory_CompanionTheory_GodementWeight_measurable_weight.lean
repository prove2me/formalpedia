-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementWeight.measurable_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:02.599473+00:00
-- url     : https://prove2.me/submissions/33cb768a-02b2-4d14-9070-1aadf9f32e63

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Theorems.hex_96.hex_46.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_det_of
import Theorems.hex_81.hex_2d.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_sg
import Theorems.hex_f3.hex_6e.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_Wm_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementWeight
open Ad3.LR
namespace GlobalTheory.CompanionTheory.GodementWeight
theorem _root_.solution (k : ℕ) :
    Measurable (fun h : M22 => Wm k (Matrix.of h)⁻¹ * sg (Matrix.of h).det *
      ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) := by
  refine ((measurable_Wm_inv k).mul (measurable_sg measurable_det_of)).mul ?_
  exact Complex.measurable_ofReal.comp (measurable_det_of.abs.pow_const _)
end GlobalTheory.CompanionTheory.GodementWeight
