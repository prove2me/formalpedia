-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isUnit_ofRad_of_mult_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:18:14.117738+00:00
-- url     : https://prove2.me/submissions/98a97f4b-f9ce-475b-9304-4311c5f05dab

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_ff.hex_48.Thm_GroundTheory_PAdicHodge_TeichLift_normR_eq_of_mult_zero
import Theorems.hex_1c.hex_0c.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_1b.hex_d2.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_apply
import Theorems.hex_3c.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_of_bounded
import Theorems.hex_1c.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_pow
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_ab.hex_a8.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_iff
import Theorems.hex_f4.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_res_injective
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
import Theorems.hex_f2.hex_1a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_64263cade071
import Theorems.hex_44.hex_07.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__InvExt_aed44c819c46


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0)
    (h : ∀ σ : ℝ, 0 < σ → σ < ρ0 → T.mult x σ = 0) : IsUnit (T.ofRad ρ0 x) := by
  set ρ1 := halfRad ρ0 with hρ1def
  have hρ1v : (ρ1 : ℝ) = ρ0 / 2 := rfl
  have hρ1lt : (ρ1 : ℝ) < ρ0 := by rw [hρ1v]; linarith [ρ0.2.1]
  have hρ1pos : (0 : ℝ) < ρ1 := ρ1.2.1
  set n := T.lowIdx x ρ1 with hndef
  set x1 := T.res (halfRad_le ρ0) x with hx1
  set w : T.RobbaExt ρ1 :=
    if 0 ≤ n then T.πInvExt ρ1 ^ n.toNat else T.πExt ρ1 ^ (-n).toNat with hwdef
  set wi : T.RobbaExt ρ1 :=
    if 0 ≤ n then T.πExt ρ1 ^ n.toNat else T.πInvExt ρ1 ^ (-n).toNat with hwidef
  have hwwi : w * wi = 1 := by
    rw [hwdef, hwidef]
    split_ifs
    · rw [← mul_pow, mul_comm, T.πExt_mul_πInvExt, one_pow]
    · rw [← mul_pow, T.πExt_mul_πInvExt, one_pow]
  have hNw : ∀ σ : Set.Ioc (0 : ℝ) ρ1, T.extNorm ρ1 σ w = (σ : ℝ) ^ (-n) := by
    intro σ
    have hσ := rad_pos ρ1 σ
    rw [hwdef]
    split_ifs with hn
    · rw [extNorm_pow, extNorm_πInvExt, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg hn, zpow_neg]
    · rw [extNorm_pow, extNorm_πExt, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  set C := T.normR x ρ1 * (ρ1 : ℝ) ^ (-n) with hC
  have hC0 : 0 ≤ C := by
    rw [hC, T.normR_eq x ⟨ρ1, hρ1pos, hρ1lt.le⟩]
    exact mul_nonneg (T.extNorm_nonneg _ _) (zpow_pos hρ1pos _).le
  have hz : ∀ σ : Set.Ioc (0 : ℝ) ρ1, T.extNorm ρ1 σ (x1 * w) = C := by
    intro σ
    have hσ := rad_pos ρ1 σ
    rw [extNorm_mul, hNw, hx1, T.extNorm_res, ← T.normR_eq x,
      T.normR_eq_of_mult_zero hx h hσ σ.2.2 hρ1lt, hC, div_zpow, zpow_neg, zpow_neg]
    field_simp
    rw [← hndef]; ring
  obtain ⟨X, hX, hres⟩ := T.exists_gamma_of_bounded hC0 (fun σ => (hz σ).le)
  have hmem : T.ofRad ρ1 (x1 * w) ∈ T.edagToTilde.range := by
    refine ⟨⟨algebraMap Γ T.B X, T.Econ_le_Edag _ hX⟩, ?_⟩
    rw [T.edagToTilde_apply hX]
    show T.ofRad (halfRad ρ1) (((⟨algebraMap Γ T.B X, hX⟩ : T.Econ (halfRad ρ1))) :
      T.RobbaExt (halfRad ρ1)) = T.ofRad ρ1 (x1 * w)
    rw [← hres, T.ofRad_res]
  have hx10 : x1 ≠ 0 := fun h0 => hx (T.res_injective _ (h0.trans (map_zero _).symm))
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hwwi; exact zero_ne_one hwwi
  have hz0 : T.ofRad ρ1 (x1 * w) ≠ 0 := by
    intro h0
    exact mul_ne_zero hx10 hw0 (T.ofRad_injective ρ1 (h0.trans (map_zero _).symm))
  have hu := (T.isUnit_iff _).2 ⟨hz0, hmem⟩
  have hx' : T.ofRad ρ0 x = T.ofRad ρ1 (x1 * w) * T.ofRad ρ1 wi := by
    rw [← map_mul, mul_assoc, hwwi, mul_one, hx1, T.ofRad_res]
  rw [hx']
  refine hu.mul (IsUnit.of_mul_eq_one (T.ofRad ρ1 w) ?_)
  rw [← map_mul, mul_comm, hwwi, map_one]
end GroundTheory.PAdicHodge.TeichLift
