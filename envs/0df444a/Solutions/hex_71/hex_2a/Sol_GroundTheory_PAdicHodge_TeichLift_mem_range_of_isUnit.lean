-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mem_range_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:52.479215+00:00
-- url     : https://prove2.me/submissions/5e6167b9-c763-4ac8-bb78-5b3da9fc5e4b

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_3c.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_of_bounded
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
import Theorems.hex_44.hex_07.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__InvExt_aed44c819c46
import Theorems.hex_1c.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_pow
import Theorems.hex_00.hex_71.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__InvExt_8243754a4bf9
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_1b.hex_d2.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_apply
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_32.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_mem_Econ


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaTilde} (hx : IsUnit x) : x ∈ T.edagToTilde.range := by
  obtain ⟨y, hxy⟩ := hx.exists_right_inv
  obtain ⟨ρ1, x', y', rfl, rfl⟩ := T.exists_ofRad₂ x y
  have h1 : x' * y' = 1 := T.ofRad_injective ρ1 (by rw [map_mul, hxy, map_one])
  have hN : ∀ ρ, T.extNorm ρ1 ρ x' * T.extNorm ρ1 ρ y' = 1 := fun ρ => by
    rw [← extNorm_mul, h1, extNorm_one]
  have hypos : ∀ ρ, 0 < T.extNorm ρ1 ρ y' := fun ρ => by
    rcases (T.extNorm_nonneg ρ y').lt_or_eq with h | h
    · exact h
    · have := hN ρ; rw [← h, mul_zero] at this; exact absurd this zero_ne_one
  have hρ1 : 0 < (ρ1 : ℝ) := ρ1.2.1
  set ρ2 : Set.Ioc (0 : ℝ) ρ1 := ⟨(ρ1 : ℝ) / 2, by positivity, by linarith⟩ with hρ2def
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
    (T.extNorm ρ1 (topRad ρ1) y' / T.extNorm ρ1 ρ2 y') (show (1 : ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ (hypos ρ2)] at hM
  set w := y' * T.πInvExt ρ1 ^ M with hwdef
  set z := x' * T.πExt ρ1 ^ M with hzdef
  have hzw : z * w = 1 := by
    rw [hzdef, hwdef, show x' * T.πExt ρ1 ^ M * (y' * T.πInvExt ρ1 ^ M) =
      (x' * y') * (T.πExt ρ1 * T.πInvExt ρ1) ^ M by ring, h1, T.πExt_mul_πInvExt, one_pow, one_mul]
  have hNw : ∀ ρ : Set.Ioc (0 : ℝ) ρ1, T.extNorm ρ1 ρ w = T.extNorm ρ1 ρ y' * ((ρ : ℝ)⁻¹) ^ M :=
    fun ρ => by rw [hwdef, extNorm_mul, extNorm_pow, extNorm_πInvExt]
  have hNzw : ∀ ρ, T.extNorm ρ1 ρ z * T.extNorm ρ1 ρ w = 1 := fun ρ => by
    rw [← extNorm_mul, hzw, extNorm_one]
  have hwpos : ∀ ρ, 0 < T.extNorm ρ1 ρ w := fun ρ => by
    rw [hNw]; exact mul_pos (hypos ρ) (pow_pos (inv_pos.2 (rad_pos ρ1 ρ)) M)
  have hw12 : T.extNorm ρ1 (topRad ρ1) w ≤ T.extNorm ρ1 ρ2 w := by
    rw [hNw, hNw]
    have e : ((ρ2 : ℝ))⁻¹ ^ M = 2 ^ M * ((topRad ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ)⁻¹ ^ M := by
      show ((ρ1 : ℝ) / 2)⁻¹ ^ M = 2 ^ M * ((ρ1 : ℝ))⁻¹ ^ M
      rw [inv_div, div_eq_mul_inv, mul_pow]
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.2 hρ1.le) M)
    rw [mul_comm]; exact hM.le
  have hρ2lt : (ρ2 : ℝ) < ρ1 := by show (ρ1 : ℝ) / 2 < ρ1; linarith
  have hwlow : ∀ ρ : Set.Ioc (0 : ℝ) ρ1, (ρ : ℝ) ≤ ρ2 →
      T.extNorm ρ1 ρ2 w ≤ T.extNorm ρ1 ρ w := by
    intro ρ hρ
    rcases hρ.lt_or_eq with hlt | heq
    · obtain ⟨t, ht0, ht1, hρt⟩ := exists_interp_exponent (a := (ρ : ℝ)) (r := ρ2) (b := ρ1)
        (rad_pos ρ1 ρ) hlt hρ2lt
      have hI := T.extNorm_interp_le ρ (topRad ρ1) ρ2 ht0.le ht1.le hρt w
      have hp := hwpos ρ2
      have h2 : T.extNorm ρ1 ρ2 w ^ (1 - t) * T.extNorm ρ1 ρ2 w ^ t ≤
          T.extNorm ρ1 ρ w ^ (1 - t) * T.extNorm ρ1 ρ2 w ^ t := by
        calc T.extNorm ρ1 ρ2 w ^ (1 - t) * T.extNorm ρ1 ρ2 w ^ t = T.extNorm ρ1 ρ2 w := by
              rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
          _ ≤ T.extNorm ρ1 ρ w ^ (1 - t) * T.extNorm ρ1 (topRad ρ1) w ^ t := hI
          _ ≤ T.extNorm ρ1 ρ w ^ (1 - t) * T.extNorm ρ1 ρ2 w ^ t :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (T.extNorm_nonneg _ _) hw12 ht0.le)
                (Real.rpow_nonneg (T.extNorm_nonneg _ _) _)
      have h3 := le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hp t)
      exact (Real.rpow_le_rpow_iff hp.le (T.extNorm_nonneg _ _) (by linarith)).1 h3
    · rw [show ρ = ρ2 from Subtype.ext heq]
  set z2 := T.res (halfRad_le ρ1) z with hz2def
  have hz2 : ∀ ρ : Set.Ioc (0 : ℝ) (halfRad ρ1),
      T.extNorm (halfRad ρ1) ρ z2 ≤ (T.extNorm ρ1 ρ2 w)⁻¹ := by
    intro ρ
    rw [hz2def, T.extNorm_res]
    have hz' : T.extNorm ρ1 ⟨ρ, ρ.2.1, ρ.2.2.trans (halfRad_le ρ1)⟩ z =
        (T.extNorm ρ1 ⟨ρ, ρ.2.1, ρ.2.2.trans (halfRad_le ρ1)⟩ w)⁻¹ :=
      eq_inv_of_mul_eq_one_left (hNzw _)
    rw [hz']
    exact inv_anti₀ (hwpos ρ2) (hwlow _ ρ.2.2)
  obtain ⟨X, hX, hres⟩ := T.exists_gamma_of_bounded (inv_nonneg.2 (hwpos ρ2).le) hz2
  have hx' : x' = z * T.πInvExt ρ1 ^ M := by
    rw [hzdef, mul_assoc, ← mul_pow, T.πExt_mul_πInvExt, one_pow, mul_one]
  refine ⟨⟨algebraMap Γ T.B X, T.Econ_le_Edag _ hX⟩ *
    ⟨_, T.Econ_le_Edag ρ1 (T.invSelf_mem_Econ ρ1)⟩ ^ M, ?_⟩
  rw [map_mul, map_pow, ← T.ofRad_πInvExt, T.edagToTilde_apply hX, hx', map_mul, map_pow]
  congr 1
  show T.ofRad (halfRad (halfRad ρ1)) (((⟨algebraMap Γ T.B X, hX⟩ : T.Econ (halfRad (halfRad ρ1)))) :
    T.RobbaExt (halfRad (halfRad ρ1))) = T.ofRad ρ1 z
  rw [← hres, T.ofRad_res, hz2def, T.ofRad_res]
end GroundTheory.PAdicHodge.TeichLift
