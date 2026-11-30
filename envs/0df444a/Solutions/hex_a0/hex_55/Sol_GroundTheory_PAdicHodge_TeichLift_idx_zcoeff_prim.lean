-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.idx_zcoeff_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:45.318181+00:00
-- url     : https://prove2.me/submissions/be00d7fb-5ddb-472e-bf3b-d1abd4e28afd

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_86.hex_b6.Thm_GroundTheory_PAdicHodge_TeichLift_idx_eq_of_domSet_singleton
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_7b.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_prim
import Theorems.hex_08.hex_6c.Thm_GroundTheory_PAdicHodge_TeichLift_idx_prim_self
import Theorems.hex_22.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_prim_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    lowIndex (T.zcoeff (ξ : Γ)) σ = (if σ ≤ T.ptRad ξ then 0 else 1) ∧
      highIndex (T.zcoeff (ξ : Γ)) σ = (if σ < T.ptRad ξ then 0 else 1) := by
  set r := T.ptRad ξ with hrdef
  have hr0 : 0 < r := T.ptRad_pos' hξ
  have hc := T.convergesAt_of_mem_int ξ.2 hσ0 hσ1
  have hne : T.zcoeff (ξ : Γ) ≠ 0 := by
    intro h; have := congrFun h 0; rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, T.zcoeff_natCast] at this
    exact hξ.coeff_zero_ne this
  have hg : gaussNorm (T.zcoeff (ξ : Γ)) σ = max r σ := T.gaussNorm_prim hξ hσ0 hσ1
  have w0 : ‖T.zcoeff (ξ : Γ) 0‖ * σ ^ (0 : ℤ) = r := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, T.zcoeff_natCast]; simp [hrdef, ptRad]
  have w1 : ‖T.zcoeff (ξ : Γ) 1‖ * σ ^ (1 : ℤ) = σ := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, T.zcoeff_natCast, hξ.norm_coeff_one, one_mul,
      Nat.cast_one, zpow_one]
  have wlarge : ∀ n : ℤ, 2 ≤ n → ‖T.zcoeff (ξ : Γ) n‖ * σ ^ n < σ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ n by omega)
    rw [T.zcoeff_natCast, zpow_natCast]
    have hk : 2 ≤ k := by omega
    calc ‖T.coeff (ξ : Γ) k‖ * σ ^ k ≤ 1 * σ ^ k :=
          mul_le_mul_of_nonneg_right (T.norm_coeff_prim_le hξ k) (by positivity)
      _ < σ := by
          rw [one_mul]
          calc σ ^ k ≤ σ ^ 2 := pow_le_pow_of_le_one hσ0.le hσ1.le hk
            _ < σ := by nlinarith
  have wneg : ∀ n : ℤ, n < 0 → ‖T.zcoeff (ξ : Γ) n‖ * σ ^ n = 0 := fun n hn => by
    rw [T.zcoeff_of_neg _ hn, norm_zero, zero_mul]
  have hdom : ∀ n, n ∈ domSet (T.zcoeff (ξ : Γ)) σ ↔
      ‖T.zcoeff (ξ : Γ) n‖ * σ ^ n = max r σ := fun n => by
    simp only [domSet, Set.mem_setOf_eq, hg]
  rcases lt_trichotomy σ r with hlt | heq | hgt
  · have h0 : (0 : ℤ) ∈ domSet (T.zcoeff (ξ : Γ)) σ := by
      rw [hdom, w0, max_eq_left hlt.le]
    have hu : ∀ n ∈ domSet (T.zcoeff (ξ : Γ)) σ, n = 0 := by
      intro n hn
      rw [hdom, max_eq_left hlt.le] at hn
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hneg | hpos
      · rw [wneg n hneg] at hn; linarith
      · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
        · rw [w1] at hn; linarith
        · have := wlarge n h2; linarith
    have := idx_eq_of_domSet_singleton hσ0 hc hne h0 hu
    rw [if_pos hlt.le, if_pos hlt]
    exact this
  · have hs := T.idx_prim_self hξ
    subst heq
    rw [if_pos le_rfl, if_neg (lt_irrefl _)]
    exact hs
  · have h1 : (1 : ℤ) ∈ domSet (T.zcoeff (ξ : Γ)) σ := by
      rw [hdom, w1, max_eq_right hgt.le]
    have hu : ∀ n ∈ domSet (T.zcoeff (ξ : Γ)) σ, n = 1 := by
      intro n hn
      rw [hdom, max_eq_right hgt.le] at hn
      by_contra hn1
      rcases (show n < 0 ∨ n = 0 ∨ 2 ≤ n by omega) with hneg | rfl | h2
      · rw [wneg n hneg] at hn; linarith
      · rw [w0] at hn; linarith
      · have := wlarge n h2; linarith
    have := idx_eq_of_domSet_singleton hσ0 hc hne h1 hu
    rw [if_neg (not_le.2 hgt), if_neg (not_lt.2 hgt.le)]
    exact this
end GroundTheory.PAdicHodge.TeichLift
