-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntZero.hasSum_floorHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:21.494747+00:00
-- url     : https://prove2.me/submissions/7f172af2-f9dd-4181-9bc2-0cd31414fa87

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumFloorHalf
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntZero
variable {M : ℕ} [NeZero M]
namespace GlobalTheory.CompanionTheory.HalfIntZero
theorem _root_.solution (p : ℕ) (X : ℂ) (hX : ‖(p : ℂ) * X ^ 2‖ < 1) :
    HasSum (fun j : ℕ => ((p ^ (j / 2) : ℕ) : ℂ) * X ^ j) ((1 - p * X ^ 2)⁻¹ + X * (1 - p * X ^ 2)⁻¹) := by
  have hg := hasSum_geometric_of_norm_lt_one hX
  have he : HasSum (fun k : ℕ => ((p ^ ((2 * k) / 2) : ℕ) : ℂ) * X ^ (2 * k)) ((1 - p * X ^ 2)⁻¹) := by
    have : (fun k : ℕ => ((p ^ ((2 * k) / 2) : ℕ) : ℂ) * X ^ (2 * k)) = fun k : ℕ => ((p : ℂ) * X ^ 2) ^ k := by
      funext k
      rw [Nat.mul_div_cancel_left k (by norm_num : 0 < 2), mul_pow, pow_mul]
      push_cast
      rfl
    rw [this]
    exact hg
  have ho : HasSum (fun k : ℕ => ((p ^ ((2 * k + 1) / 2) : ℕ) : ℂ) * X ^ (2 * k + 1)) (X * (1 - p * X ^ 2)⁻¹) := by
    have : (fun k : ℕ => ((p ^ ((2 * k + 1) / 2) : ℕ) : ℂ) * X ^ (2 * k + 1)) = fun k : ℕ => X * ((p : ℂ) * X ^ 2) ^ k := by
      funext k
      have h : (2 * k + 1) / 2 = k := by omega
      rw [h, mul_pow, pow_succ, pow_mul]
      push_cast
      ring
    rw [this]
    exact hg.mul_left X
  exact HasSum.even_add_odd he ho
end GlobalTheory.CompanionTheory.HalfIntZero
