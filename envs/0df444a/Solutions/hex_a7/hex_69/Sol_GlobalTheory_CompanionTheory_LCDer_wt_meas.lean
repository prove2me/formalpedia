-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.wt_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:18.036403+00:00
-- url     : https://prove2.me/submissions/d6a48d17-3ab8-4b45-8949-46db675c8940

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_d5.hex_8f.Thm_GlobalTheory_CompanionTheory_LCDer_ph_meas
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
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (k : ℕ) : AEStronglyMeasurable (wt k) (volume : Measure (M22 × ℂ)) := by
  have hdet : Continuous (fun p : M22 × ℂ => (Matrix.of p.1).det) :=
    Continuous.matrix_det (by exact continuous_fst)
  have h1 : Measurable (fun p : M22 × ℂ => ph (4 * (k : ℤ) - 4) p.2) := (ph_meas _).comp measurable_snd
  have h2 : Measurable (fun p : M22 × ℂ => ph (-(2 * (k : ℤ) - 2)) (Matrix.of p.1).det) :=
    (ph_meas _).comp hdet.measurable
  have h3 : Measurable (fun p : M22 × ℂ => ((‖(Matrix.of p.1).det‖ ^ (-(2 : ℝ)) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (hdet.norm.measurable.pow_const _)
  exact ((h1.mul h2).mul h3).aestronglyMeasurable
end GlobalTheory.CompanionTheory.LCDer
