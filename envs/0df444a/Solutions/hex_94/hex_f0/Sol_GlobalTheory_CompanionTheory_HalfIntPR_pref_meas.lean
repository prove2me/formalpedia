-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.pref_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:13.733606+00:00
-- url     : https://prove2.me/submissions/d1ba249e-122b-4f92-ab5a-3940b1871493

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution (L k ν : ℕ) (s : ℂ) : Measurable (pref L k ν s) := by
  have hc : Measurable (fun z : ℍ => (z : ℂ)) := UpperHalfPlane.continuous_coe.measurable
  have hw : Measurable (fun z : ℍ => -1 / (z : ℂ)) := measurable_const.div hc
  have him : Measurable (fun z : ℍ => (((-1 / (z : ℂ)).im : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Complex.measurable_im.comp hw)
  have hre : Measurable (fun z : ℍ => (((-1 / (z : ℂ)).re : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Complex.measurable_re.comp hw)
  have hy : Measurable (fun z : ℍ => ((z.im : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Complex.measurable_im.comp hc)
  unfold pref KK
  exact ((hy.pow_const _).mul_const _).div
    (((him.sub (measurable_const.mul hre)).pow_const _).mul
      ((him.add (measurable_const.mul hre)).pow_const _))
end GlobalTheory.CompanionTheory.HalfIntPR
