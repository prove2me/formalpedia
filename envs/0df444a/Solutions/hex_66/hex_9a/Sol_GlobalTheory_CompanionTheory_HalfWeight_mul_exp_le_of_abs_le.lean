-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.mul_exp_le_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:34.528258+00:00
-- url     : https://prove2.me/submissions/9c05329d-599f-4011-a899-ded261ad904f

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_96.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierContinuationDecay
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution {c E y : ℝ} (hy : 0 ≤ y) (hc : |c| ≤ E) :
    c * Real.exp (c * y) ≤ E * Real.exp (E * y) := by
  have hE : 0 ≤ E := (abs_nonneg c).trans hc
  have h1 : c ≤ E := (le_abs_self c).trans hc
  have h2 : Real.exp (c * y) ≤ Real.exp (E * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hy)
  calc c * Real.exp (c * y) ≤ E * Real.exp (c * y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ E * Real.exp (E * y) := mul_le_mul_of_nonneg_left h2 hE
end GlobalTheory.CompanionTheory.HalfWeight
