-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:53.742816+00:00
-- url     : https://prove2.me/submissions/a4e3fcd7-cc92-4568-a2a7-3b5e00e482b4

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_d1.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_norm_coeffB_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b : T.B} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (h : ∀ n, ‖T.coeffB b n‖ ≤ θ) {Q : ℕ} (hQ : 1 ≤ Q) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    gaussNorm (T.coeffB b) σ ^ Q ≤ θ ^ (Q - 1) * gaussNorm (T.coeffB b) (σ ^ Q) := by
  have hρ0 : 0 < σ ^ Q := pow_pos hσ0 Q
  have hρ1 : σ ^ Q < 1 := pow_lt_one₀ hσ0.le hσ1 (by omega)
  have hc := T.convergesAt_of_norm_coeffB_le hθ0 h hρ0 hρ1
  set X := θ ^ (Q - 1) * gaussNorm (T.coeffB b) (σ ^ Q)
  have hX : 0 ≤ X := mul_nonneg (pow_nonneg hθ0 _) (gaussNorm_nonneg hρ0)
  have hQ0 : Q ≠ 0 := by omega
  have hterm : ∀ n : ℤ, ‖T.coeffB b n‖ * σ ^ n ≤ X ^ ((Q : ℝ)⁻¹) := by
    intro n
    have ha : 0 ≤ ‖T.coeffB b n‖ * σ ^ n := mul_nonneg (norm_nonneg _) (zpow_pos hσ0 n).le
    have hpow : (‖T.coeffB b n‖ * σ ^ n) ^ Q ≤ X := by
      have e : (‖T.coeffB b n‖ * σ ^ n) ^ Q =
          ‖T.coeffB b n‖ ^ (Q - 1) * (‖T.coeffB b n‖ * (σ ^ Q) ^ n) := by
        rw [mul_pow, ← zpow_natCast (σ ^ n), ← zpow_mul, ← zpow_natCast σ Q, ← zpow_mul,
          mul_comm n]
        rw [show ‖T.coeffB b n‖ ^ Q = ‖T.coeffB b n‖ ^ (Q - 1) * ‖T.coeffB b n‖ by
          rw [← pow_succ]; congr 1; omega]
        ring
      rw [e]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h n) _) (hc.le_gaussNorm n)
        (mul_nonneg (norm_nonneg _) (zpow_pos hρ0 n).le) (pow_nonneg hθ0 _)
    calc ‖T.coeffB b n‖ * σ ^ n = ((‖T.coeffB b n‖ * σ ^ n) ^ Q) ^ ((Q : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast ha hQ0).symm
      _ ≤ X ^ ((Q : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha _) hpow (by positivity)
  calc gaussNorm (T.coeffB b) σ ^ Q ≤ (X ^ ((Q : ℝ)⁻¹)) ^ Q :=
        pow_le_pow_left₀ (gaussNorm_nonneg hσ0) (gaussNorm_le hterm) _
    _ = X := Real.rpow_inv_natCast_pow hX hQ0
end GroundTheory.PAdicHodge.TeichLift
