-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightKernel.continuous_KK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:59.835461+00:00
-- url     : https://prove2.me/submissions/40c6d5a5-6e96-40ef-b708-1364796cb4f2

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
import Theorems.hex_a6.hex_aa.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_slit_add
import Theorems.hex_db.hex_6b.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_slit_sub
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
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel
namespace GlobalTheory.CompanionTheory.HalfWeightKernel
theorem _root_.solution (α β : ℂ) {y : ℝ} (hy : 0 < y) : Continuous (KK α β y) := by
  unfold KK
  refine Continuous.mul ?_ ?_
  · exact Continuous.cpow (by fun_prop) continuous_const (slit_sub hy)
  · exact Continuous.cpow (by fun_prop) continuous_const (slit_add hy)
end GlobalTheory.CompanionTheory.HalfWeightKernel
