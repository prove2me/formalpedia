-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_sol_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:04:28.544549+00:00
-- url     : https://prove2.me/submissions/336fc9ca-d521-4fe7-9c52-5d6b915998c7

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_2d.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_num_spec
import Theorems.hex_d3.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_pow_mul_pow
import Theorems.hex_c1.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_eq_num_mul
import Theorems.hex_1e.hex_79.Thm_GroundTheory_PAdicHodge_TeichLift_zcoeff_weight_le
import Theorems.hex_dd.hex_09.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_invSelf
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_81.hex_e2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_linear_sol
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_76.hex_8a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
import Theorems.hex_82.hex_17.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_zcoeff___pow_1768146d2888
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {b : T.B} (hbig : ∀ n, T.coeffB b n = 0 ∨ θ ≤ ‖T.coeffB b n‖) :
    ∃ z : T.B, F.toB z - algebraMap Γ T.B T.π ^ c * z = b ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ConvergesAt (T.coeffB b) ρ → ∀ n, ‖T.coeffB z n‖ * ρ ^ n ≤ θ⁻¹ * gaussNorm (T.coeffB b) ρ := by
  by_cases hb0 : b = 0
  · refine ⟨0, by simp [hb0], fun ρ hρ0 _ hb n => ?_⟩
    rw [← map_zero (algebraMap Γ T.B), T.coeffB_algebraMap, (T.zcoeff_eq_zero_iff 0).2 rfl]
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact mul_nonneg (inv_nonneg.2 hθ.le) (gaussNorm_nonneg hρ0)
  obtain ⟨v, hvint, huv, hv1⟩ := F.exists_inv_u
  set N := T.den b
  set x := T.num b
  have hx0 : x ≠ 0 := by
    intro h
    apply hb0
    rw [T.eq_num_mul b]
    change algebraMap Γ T.B x * _ = 0
    rw [h, map_zero, zero_mul]
  obtain ⟨m, x', hxx', hx'0, hz⟩ := T.exists_eq_π_pow_mul hx0
  set α := F.u ^ m * v ^ N
  have hα : α ∈ T.int := mul_mem (pow_mem F.u_mem_int m) (pow_mem hvint N)
  have hα1 : ‖T.red α‖ = 1 := by
    simp only [α, map_mul, map_pow, norm_mul, norm_pow, F.norm_red_u, hv1, one_pow, one_mul]
  obtain ⟨z', hz'eq, hz'b⟩ := F.exists_linear_sol ha hα hα1 (T.π ^ c) x'
  set P : T.B := algebraMap Γ T.B (T.π ^ m) * IsLocalization.Away.invSelf T.π ^ N
  have hP : F.toB P = P * algebraMap Γ T.B α := by
    simp only [P, α, map_mul, map_pow, F.toB_algebraMap, F.φ_π, F.toB_invSelf huv]
    ring
  refine ⟨algebraMap Γ T.B z' * P, ?_, fun ρ hρ0 hρ1 hb n => ?_⟩
  · rw [map_mul, hP, F.toB_algebraMap]
    have : algebraMap Γ T.B (F.φ z') * (P * algebraMap Γ T.B α) -
        algebraMap Γ T.B T.π ^ c * (algebraMap Γ T.B z' * P) =
        algebraMap Γ T.B (α * F.φ z' - T.π ^ c * z') * P := by
      simp only [map_sub, map_mul, map_pow]; ring
    rw [this, hz'eq, T.eq_num_mul b]
    change _ = algebraMap Γ T.B x * _
    simp only [P, hxx', map_mul]; ring
  ·
    have hbx : T.coeffB b = fun k => T.zcoeff x' (k + ((N : ℤ) - m)) := by
      rw [T.coeffB_eq (T.num_spec b)]
      funext k
      change T.zcoeff x (k + N) = _
      rw [hz]
      congr 1; ring
    have hx'c : ConvergesAt (T.zcoeff x') ρ := by
      rw [hbx, convergesAt_shift_iff hρ0] at hb; exact hb
    have hgb : gaussNorm (T.coeffB b) ρ = gaussNorm (T.zcoeff x') ρ * ρ ^ (-((N : ℤ) - m)) := by
      rw [hbx, gaussNorm_shift hρ0]
    set G := gaussNorm (T.zcoeff x') ρ
    have hG : θ ≤ G := by
      have h0 := T.weight_natCast_le hx'c 0
      simp only [Nat.cast_zero, zpow_zero, mul_one, coeff_zero] at h0
      refine le_trans ?_ h0
      have := hbig (((m : ℤ) - N))
      rw [hbx] at this
      simp only [show (m : ℤ) - N + (N - m) = 0 by ring] at this
      rcases this with h | h
      · exfalso; apply hx'0
        have e : T.zcoeff x' 0 = T.red x' := by simpa using T.zcoeff_natCast x' 0
        rw [← e]; exact h
      · have e : T.zcoeff x' 0 = T.red x' := by simpa using T.zcoeff_natCast x' 0
        rwa [e] at h
    set Y := max 1 G
    have hY1 : 1 ≤ Y := le_max_left _ _
    have hYq : 2 ≤ p ^ F.a := F.two_le_q ha
    have hγ : ConvergesAt (T.zcoeff (T.π ^ c)) ρ := by
      rw [zcoeff_π_pow]; exact convergesAt_pi_single _ _ _
    have hγY : gaussNorm (T.zcoeff (T.π ^ c)) ρ ≤ Y ^ (p ^ F.a - 1) := by
      rw [zcoeff_π_pow, gaussNorm_pi_single _ _ hρ0, norm_one, one_mul, zpow_natCast]
      exact (pow_le_one₀ hρ0.le hρ1.le).trans (one_le_pow₀ hY1)
    have hyY : G ≤ Y ^ p ^ F.a := (le_max_right _ _).trans (le_self_pow₀ hY1 (by omega))
    have hw := hz'b ρ Y hρ0 hρ1 hγ hx'c (zero_le_one.trans hY1) hγY hyY
    have hYG : Y ≤ θ⁻¹ * G := by
      refine max_le ?_ ?_
      · rw [le_inv_mul_iff₀ hθ]; simpa using hG
      · exact le_mul_of_one_le_left (hθ.le.trans hG) (one_le_inv₀ hθ |>.2 hθ1)
    have hzc : T.coeffB (algebraMap Γ T.B z' * P) = fun k => T.zcoeff z' (k + ((N : ℤ) - m)) := by
      have : (algebraMap Γ T.B z' * P) * algebraMap Γ T.B T.π ^ N =
          algebraMap Γ T.B (T.π ^ m * z') := by
        simp only [P, map_mul, map_pow]
        rw [show ∀ a b c d : T.B, a * (b * c) * d = a * b * (c * d) by intros; ring,
          T.invSelf_pow_mul_pow, mul_one, mul_comm]
      rw [T.coeffB_eq this]
      funext k
      rw [show k + ((N : ℤ) - m) = k + N - m by ring]
      have := T.zcoeff_π_pow_mul m z' (k + N - m)
      rw [sub_add_cancel] at this
      exact this
    rw [hzc]
    simp only
    have hwz := T.zcoeff_weight_le (zero_le_one.trans hY1) hw (n + ((N : ℤ) - m))
    calc ‖T.zcoeff z' (n + ((N : ℤ) - m))‖ * ρ ^ n
        = (‖T.zcoeff z' (n + ((N : ℤ) - m))‖ * ρ ^ (n + ((N : ℤ) - m))) * ρ ^ (-((N : ℤ) - m)) := by
          rw [mul_assoc, ← zpow_add₀ hρ0.ne', add_neg_cancel_right]
      _ ≤ Y * ρ ^ (-((N : ℤ) - m)) := mul_le_mul_of_nonneg_right hwz (zpow_pos hρ0 _).le
      _ ≤ θ⁻¹ * G * ρ ^ (-((N : ℤ) - m)) := mul_le_mul_of_nonneg_right hYG (zpow_pos hρ0 _).le
      _ = θ⁻¹ * gaussNorm (T.coeffB b) ρ := by rw [hgb]; ring
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
