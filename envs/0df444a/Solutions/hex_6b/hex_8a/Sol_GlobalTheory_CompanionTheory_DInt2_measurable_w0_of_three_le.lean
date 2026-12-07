-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.measurable_w0_of_three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:25.53205+00:00
-- url     : https://prove2.me/submissions/b899a5b3-8007-45a9-982d-36ceed90a191

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Definitions.hex_f3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondWeightIntegralBound
import Theorems.hex_92.hex_57.Thm_GlobalTheory_CompanionTheory_DInt2_continuous_det
import Theorems.hex_7c.hex_db.Thm_GlobalTheory_CompanionTheory_DInt2_isOpen_pos
import Theorems.hex_52.hex_ba.Thm_GlobalTheory_CompanionTheory_DInt2_weight_zero_not_pos_det
import Theorems.hex_ec.hex_31.Thm_GlobalTheory_CompanionTheory_DInt2_measurable_al
import Theorems.hex_9d.hex_b2.Thm_GlobalTheory_CompanionTheory_DInt2_measurable_be
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_main
import Theorems.hex_54.hex_26.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_main
import Theorems.hex_88.hex_10.Thm_GlobalTheory_CompanionTheory_WeightClosed_main
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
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
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2
namespace GlobalTheory.CompanionTheory.DInt2
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) : Measurable (w0 k) := by
  have hdet : Measurable (fun h : M22 => (Matrix.of h).det) := continuous_det.measurable
  have hF : Measurable (fun h : M22 => (((Matrix.of h).det : ℝ) : ℂ) ^ (k - 1) *
      (al h) ^ (-(2 * (k : ℤ) - 1)) * Complex.exp (2 * Real.pi * Complex.I * (be h / al h))) := by
    have h1 := Complex.measurable_ofReal.comp hdet
    have h2 := measurable_al
    have h3 := measurable_be
    exact ((h1.pow_const _).mul (h2.pow_const _)).mul
      (Complex.measurable_exp.comp (measurable_const.mul (h3.div h2)))
  have hs : MeasurableSet {h : M22 | 0 < (Matrix.of h).det} := isOpen_pos.measurableSet
  have : w0 k = fun h : M22 => if 0 < (Matrix.of h).det then ((((Matrix.of h).det : ℝ) : ℂ) ^ (k - 1) *
      (al h) ^ (-(2 * (k : ℤ) - 1)) * Complex.exp (2 * Real.pi * Complex.I * (be h / al h))) else 0 := by
    funext h
    split_ifs with hd
    · exact GlobalTheory.CompanionTheory.WeightClosed.main k hk h hd
    · exact weight_zero_not_pos_det k h hd
  rw [this]
  exact Measurable.ite hs hF measurable_const
end GlobalTheory.CompanionTheory.DInt2
