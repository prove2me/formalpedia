-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.nrm_normTrace_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:04:30.491613+00:00
-- url     : https://prove2.me/submissions/afd4fe74-7edd-4147-8217-17b386adea1f

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Theorems.hex_d1.hex_e3.Thm_GroundTheory_PAdicHodge_SenTateChar_natCast_mul_normTrace_eq_sum
import Theorems.hex_c2.hex_f7.Thm_GroundTheory_PAdicHodge_SenTateChar_sum_range_pow_apply_eq
import Theorems.hex_b3.hex_f2.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_pow_sub_one_apply_le
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_16.hex_84.Thm_GroundTheory_PAdicHodge_nrm_mul
import Theorems.hex_63.hex_aa.Thm_GroundTheory_PAdicHodge_nrm_natCast_le_one
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_34.hex_15.Thm_GroundTheory_PAdicHodge_nrm_sum_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.nrm_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
variable (M M' : IntermediateField K (PadicAlgCl p)) (hMM' : M ≤ M') [FiniteDimensional K M']
  {τ : Gal(PadicAlgCl p/K)} (hτM : τ ∈ M.fixingSubgroup)
  (hτp : τ ^ p ∈ M'.fixingSubgroup) (hτ1 : τ ∉ M'.fixingSubgroup)
  (hgen : ∀ σ ∈ M.fixingSubgroup, ∃ j : ℕ, ∀ y ∈ M', σ y = (τ ^ j) y)
variable {M M'} {hMM'}
include hMM' hτM hτp hτ1 hgen
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hτM' : ∀ z ∈ M', τ z ∈ M') {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ z ∈ M', nrm K (τ z - z) ≤ ρ * nrm K z) {y : PadicAlgCl p} (hy : y ∈ M') :
    nrm K (normTrace M y) * nrm K (p : PadicAlgCl p) ≤
      max (nrm K (p : PadicAlgCl p)) (ρ ^ (p - 1)) * nrm K y := by
  have hsum := natCast_mul_normTrace_eq_sum (hMM' := hMM') hτM hτp hτ1 hgen hy
  rw [sum_range_pow_apply_eq] at hsum
  rw [mul_comm, ← nrm_mul, hsum]
  set C := max (nrm K (p : PadicAlgCl p)) (ρ ^ (p - 1)) * nrm K y
  have hC : 0 ≤ C := mul_nonneg (le_trans (nrm_nonneg _) (le_max_left _ _)) (nrm_nonneg _)
  refine nrm_sum_le hC fun i hi => ?_
  rw [Finset.mem_range] at hi
  obtain ⟨-, hDi⟩ := nrm_pow_sub_one_apply_le τ hτM' hρ0 hρ hy i
  rw [nrm_mul]
  have hρi : ρ ^ i ≤ 1 := pow_le_one₀ hρ0 hρ1
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (show i < p - 1 + 1 by omega)) with hlt | heq
  ·
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (by omega : i + 1 ≠ 0) (by omega : i + 1 < p)
    rw [hc, Nat.cast_mul, nrm_mul]
    have hc1 := nrm_natCast_le_one (K := K) (Ω := PadicAlgCl p) c
    have hp1 := nrm_natCast_le_one (K := K) (Ω := PadicAlgCl p) p
    calc nrm K (p : PadicAlgCl p) * nrm K (c : PadicAlgCl p) *
          nrm K ((((τ.toLinearMap : Module.End K (PadicAlgCl p)) - 1) ^ i) y)
        ≤ nrm K (p : PadicAlgCl p) * 1 * (1 * nrm K y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc1 (nrm_nonneg _))
            (hDi.trans (mul_le_mul_of_nonneg_right hρi (nrm_nonneg _))) (nrm_nonneg _)
            (by rw [mul_one]; exact nrm_nonneg _)
      _ ≤ C := by
          rw [one_mul, mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (nrm_nonneg _)
  ·
    have hi' : i + 1 = p := by omega
    rw [hi', Nat.choose_self, Nat.cast_one, nrm_one, one_mul]
    rw [heq] at hDi
    rw [heq]
    exact hDi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (nrm_nonneg _))
end GroundTheory.PAdicHodge.SenTateChar
