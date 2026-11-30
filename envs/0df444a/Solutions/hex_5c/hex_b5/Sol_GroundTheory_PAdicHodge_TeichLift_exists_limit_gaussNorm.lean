-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_limit_gaussNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:21:16.882171+00:00
-- url     : https://prove2.me/submissions/1b02e155-6767-4f96-be5b-3a7df5451e6d

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Theorems.hex_32.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_exists_holder_lt
import Theorems.hex_70.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_coeff_add
import Theorems.hex_99.hex_d0.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub_coeffLim
import Theorems.hex_84.hex_67.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_zcoeff_sub
import Theorems.hex_c7.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_of_weight
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_ae.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_add_sub_le
import Theorems.hex_84.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_neg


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
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {x : ℕ → Γ}
    (hx : ∀ k, ConvergesAt (T.zcoeff (x k)) ρ)
    (hc : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, gaussNorm (T.zcoeff (x k - x l)) ρ ≤ ε) :
    (∀ m, CauchySeq fun k => T.coeff (x k) m) ∧ ConvergesAt (T.zcoeff (T.coeffLim x)) ρ ∧
      ∀ ε > 0, ∃ N, ∀ k ≥ N, gaussNorm (T.zcoeff (x k - T.coeffLim x)) ρ ≤ ε := by
  have hsub : ∀ k l, ConvergesAt (T.zcoeff (x k - x l)) ρ := fun k l =>
    T.convergesAt_zcoeff_sub hρ0 hρ1 (hx k) (hx l)
  have hw : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ j : ℕ, ‖T.coeff (x k - x l) j‖ * ρ ^ j ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun k hk l hl j => ?_⟩
    have := (hsub k l).le_gaussNorm j
    rw [zcoeff_natCast, zpow_natCast] at this
    exact this.trans (hN k hk l hl)
  obtain ⟨N1, hN1⟩ := hw 1 one_pos
  set C := max (gaussNorm (T.zcoeff (x N1)) ρ) 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hbd : ∀ k ≥ N1, ∀ j : ℕ, T.PrefixLe (x k) j (C / ρ ^ j) := by
    intro k hk j m hm
    have e : x k = x N1 + (x k - x N1) := by ring
    have hb : 0 ≤ C / (ρ ^ (j : ℤ)) := div_nonneg (by linarith) (zpow_pos hρ0 _).le
    have := T.norm_zcoeff_add_le (x := x N1) (y := x k - x N1) (n := (m : ℤ)) hb
      (fun i hi => norm_le_div_of_weight hρ0 hρ1.le (hi.trans (by exact_mod_cast hm))
        (((hx N1).le_gaussNorm i).trans (le_max_left _ _)))
      (fun i hi => by
        rcases lt_or_ge i 0 with hi0 | hi0
        · rw [T.zcoeff_of_neg _ hi0, norm_zero]; exact hb
        · lift i to ℕ using hi0
          refine norm_le_div_of_weight hρ0 hρ1.le (hi.trans (by exact_mod_cast hm)) ?_
          rw [zcoeff_natCast, zpow_natCast]
          exact (hN1 k hk N1 le_rfl i).trans hC1)
    rw [← e, zcoeff_natCast] at this
    rwa [zpow_natCast] at this
  have hcoeff : ∀ m, CauchySeq fun k => T.coeff (x k) m := by
    intro m
    rw [Metric.cauchySeq_iff]
    intro ε' hε'
    have hB : 0 < C / ρ ^ m := div_pos (by linarith) (pow_pos hρ0 m)
    obtain ⟨δ, hδ0, hδB, hδ⟩ := exists_holder_lt hB (coeffHolderExp_pos_le_one (p := p) m).1 hε'
    obtain ⟨N, hN⟩ := hw (δ * ρ ^ m) (mul_pos hδ0 (pow_pos hρ0 m))
    refine ⟨max N1 N, fun k hk l hl => ?_⟩
    have hk1 : N1 ≤ k := le_of_max_le_left hk
    have hkN : N ≤ k := le_of_max_le_right hk
    have hl1 : N1 ≤ l := le_of_max_le_left hl
    have hlN : N ≤ l := le_of_max_le_right hl
    have hyδ : T.PrefixLe (x k - x l) m δ := by
      have := T.prefixLe_of_weight hρ0 hρ1.le (hN k hkN l hlN) m
      rwa [mul_div_assoc, div_self (pow_pos hρ0 m).ne', mul_one] at this
    have := T.norm_coeff_add_sub_le m hδ0.le hδB (hbd l hl1 m) hyδ m le_rfl
    rw [show x l + (x k - x l) = x k by ring] at this
    rw [dist_eq_norm]
    exact lt_of_le_of_lt this (hδ δ hδ0.le le_rfl)
  refine ⟨hcoeff, ?_⟩
  set y := T.coeffLim x

  have hwy : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ j : ℕ, ‖T.coeff (x k - y) j‖ * ρ ^ j ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hw ε hε
    refine ⟨N, fun k hk j => ?_⟩
    have ht : Tendsto (fun l => T.coeff ((x k - y) + (y - x l)) j) atTop
        (𝓝 (T.coeff (x k - y) j)) := by
      refine T.tendsto_coeff_add (x k - y) j fun δ hδ => ?_
      filter_upwards [T.prefixLe_sub_coeffLim hcoeff j hδ] with l hl
      rw [← neg_sub]; exact T.prefixLe_neg hl
    have ht' := (ht.norm).mul_const (ρ ^ j)
    refine le_of_tendsto ht' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with l hl
    rw [show x k - y + (y - x l) = x k - x l by ring]
    exact hN k hk l hl j
  have hwy' : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ j : ℤ, ‖T.zcoeff (x k - y) j‖ * ρ ^ j ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hwy ε hε
    refine ⟨N, fun k hk j => ?_⟩
    rcases lt_or_ge j 0 with hj | hj
    · rw [T.zcoeff_of_neg _ hj, norm_zero, zero_mul]; exact hε.le
    · lift j to ℕ using hj
      rw [zcoeff_natCast, zpow_natCast]; exact hN k hk j
  have hyconv : ConvergesAt (T.zcoeff y) ρ := by
    refine convergesAt_of_eventually hρ0 (T.zcoeff_neg_exists _) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hwy' ε hε
    obtain ⟨N', hN'⟩ := exists_prefix_small hρ0 hρ1 (hx N) hε
    refine ⟨N', fun n hn => ?_⟩
    have hb : 0 ≤ ε / ρ ^ n := div_nonneg hε.le (zpow_pos hρ0 n).le
    have := T.norm_zcoeff_add_le (x := x N) (y := -(x N - y)) (n := n) hb
      (fun m hm => by rw [le_div_iff₀ (zpow_pos hρ0 n)]; exact hN' n hn m hm)
      (fun m hm => T.norm_zcoeff_neg_le hb fun i hi =>
        norm_le_div_of_weight hρ0 hρ1.le (hi.trans hm) (hN N le_rfl i))
    rw [show x N + -(x N - y) = y by ring, le_div_iff₀ (zpow_pos hρ0 n)] at this
    exact this
  refine ⟨hyconv, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hwy' ε hε
  exact ⟨N, fun k hk => gaussNorm_le fun j => hN k hk j⟩
end GroundTheory.PAdicHodge.TeichLift
