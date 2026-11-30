-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.outDiv_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:01:46.194003+00:00
-- url     : https://prove2.me/submissions/ad14190f-a7fb-4e5f-921a-63c4d50ea94a

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_35.hex_98.Thm_GroundTheory_PAdicHodge_Laurent_cmul_eq_sum_of_support
import Theorems.hex_ca.hex_91.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_spec
import Theorems.hex_62.hex_0c.Thm_GroundTheory_PAdicHodge_Laurent_summable_outQuot_term
import Theorems.hex_0d.hex_f9.Thm_GroundTheory_PAdicHodge_Laurent_summable_outRem_term
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
variable {h : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (hh : ConvergesAt h τ)
    (hsupp : ∀ n, n < H → h n = 0) : h = cmul (outQuot P H h) P + outRem P H h := by
  funext m
  have hQ := summable_outQuot_term hτ hPH hout hh
  have hR := summable_outRem_term hτ hPH hout hh
  have e1 : cmul (outQuot P H h) P m = ∑' k : ℕ, h (H + k) * cmul (outDiv P H k).1 P m := by
    rw [cmul_eq_sum_of_support hs]
    simp only [outQuot]
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => (hQ i).mul_right _]
    congr 1; funext k
    rw [cmul_eq_sum_of_support hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hspec : ∀ k : ℕ, cmul (outDiv P H k).1 P m =
      (Pi.single (H + (k : ℤ)) (1 : K) : ℤ → K) m - (outDiv P H k).2 m := fun k => by
    rw [← outDiv_spec hs hPH k]; simp
  have hsingle : ∑' k : ℕ, h (H + k) * (Pi.single (H + (k : ℤ)) (1 : K) : ℤ → K) m = h m := by
    rcases lt_or_ge m H with hm | hm
    · rw [hsupp m hm]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      rw [Pi.single_eq_of_ne (by omega), mul_zero]
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, m = H + k₀ := ⟨(m - H).toNat, by omega⟩
      rw [tsum_eq_single k₀ fun k hk => by
        rw [Pi.single_eq_of_ne (by omega), mul_zero], hk₀, Pi.single_eq_same, mul_one]
  have hsumS : Summable fun k : ℕ => h (H + k) * (Pi.single (H + (k : ℤ)) (1 : K) : ℤ → K) m :=
    summable_of_ne_finset_zero (s := {(m - H).toNat}) fun k hk => by
      simp only [Finset.mem_singleton] at hk
      rw [Pi.single_eq_of_ne (by omega), mul_zero]
  rw [Pi.add_apply, e1]
  simp_rw [hspec, mul_sub]
  rw [hsumS.tsum_sub (hR m), hsingle]
  simp [outRem]
end GroundTheory.PAdicHodge.Laurent
