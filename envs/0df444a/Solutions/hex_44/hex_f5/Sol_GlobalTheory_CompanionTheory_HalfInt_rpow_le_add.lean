-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.rpow_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:07.971843+00:00
-- url     : https://prove2.me/submissions/2067eae8-4c1d-480b-b429-10eb0bd6aa74

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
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
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution {e : ℝ} {A : ℕ} (h : |e| ≤ A) {y : ℝ} (hy : 0 < y) :
    y ^ e ≤ y ^ A + y⁻¹ ^ A := by
  rcases le_total 1 y with h1 | h1
  · have h2 : y ^ e ≤ y ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 ((le_abs_self e).trans h)
    rw [Real.rpow_natCast] at h2
    have h3 := pow_nonneg (inv_pos.2 hy).le A
    linarith
  · have hi : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 h1
    have h2 : y⁻¹ ^ (-e) ≤ y⁻¹ ^ (A : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hi ((neg_le_abs e).trans h)
    rw [Real.rpow_natCast, Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv] at h2
    have h3 := pow_nonneg hy.le A
    linarith
end GlobalTheory.CompanionTheory.HalfInt
