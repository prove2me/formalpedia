-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_phiPlus_eq_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:40:28.409832+00:00
-- url     : https://prove2.me/submissions/b88e72a7-8989-4e22-9039-052db5383319

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Theorems.hex_5a.hex_c6.Thm_GroundTheory_PAdicHodge_ACris_exists_phi_eq_p_mul_theta_eq
import Theorems.hex_da.hex_c8.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_eq_of_mul_eq
import Theorems.hex_fb.hex_0d.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iotaPlus_algebraMap
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (c : ℂ_[p]) :
    ∃ y : (BCrisPlus ℂ_[p] p), phiPlus ℂ_[p] p y = (p : (BCrisPlus ℂ_[p] p)) * y ∧ θdR (iotaPlus ℂ_[p] p y) = c := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖(p : ℂ_[p]) ^ N * c‖ ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hc))
      (norm_natCast_p_lt_one (p := p))
    refine ⟨N, ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖(p : ℂ_[p])‖ ^ N * ‖c‖ ≤ ‖c‖⁻¹ * ‖c‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)
  set c' : 𝒪 := ⟨(p : ℂ_[p]) ^ N * c, mem_normInteger.2 hN⟩ with hc'
  have hc'' : (c' : ℂ_[p]) = (p : ℂ_[p]) ^ N * c := rfl
  obtain ⟨u, hφ, hθ⟩ := exists_phi_eq_p_mul_theta_eq c'
  obtain ⟨y, hy⟩ : ∃ y : (BCrisPlus ℂ_[p] p), y * (p : (BCrisPlus ℂ_[p] p)) ^ (N + 2) = algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) u :=
    ⟨algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) u * Ring.inverse (p : (BCrisPlus ℂ_[p] p)) ^ (N + 2), by
      rw [mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ isUnit_p_bCrisPlus, one_pow, mul_one]⟩
  refine ⟨y, by simpa using phiPlus_eq_of_mul_eq hy (m := 1) (by rw [hφ, pow_one]), ?_⟩
  have h := congrArg (fun z => θdR (iotaPlus ℂ_[p] p z)) hy
  simp only [map_mul, map_pow, map_natCast, thetaField_iotaPlus_algebraMap, hθ] at h
  have hp0 : (p : ℂ_[p]) ^ (N + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  apply mul_right_cancel₀ hp0
  rw [h]
  push_cast
  rw [hc'']
  ring
end GroundTheory.PAdicHodge.ACris
