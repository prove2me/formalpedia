-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_int___eq_u_mul_b6e14e7da6ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:46.252569+00:00
-- url     : https://prove2.me/submissions/c1e46bfd-1882-4cb5-a9fa-94c51ef18ef1

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Theorems.hex_ab.hex_6c.Thm_GroundTheory_PAdicHodge_TeichLift_norm_le_one_of_forall_weight_le
import Theorems.hex_0d.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approxCoeff_weight_le
import Theorems.hex_ec.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approx_eq_finSum
import Theorems.hex_bd.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approx_mem
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_37.hex_5f.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_of_mem_span
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_08.hex_87.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_coeff_eq
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_ba.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_mk_sub_finSum_mem
import Theorems.hex_17.hex_bb.Thm_GroundTheory_PAdicHodge_exists_root_of_isAlgClosed
import Theorems.hex_ab.hex_c9.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) :
    ∃ y ∈ T.int, ‖T.red y‖ = 1 ∧ F.φ y = F.u * y := by
  have hq := F.two_le_q ha
  have hu0 : ∀ n : ℕ, T.red F.u ^ n ≠ 0 := fun n =>
    pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [F.norm_red_u]; exact one_ne_zero))
  have hw0 : T.red F.u ≠ 0 := by simpa using hu0 1
  choose r hr hr0 using fun (n : ℕ) (e : L) => exists_root_of_isAlgClosed hq (hu0 n) (T.red F.u) e
  set y := T.ofCoeff (F.approxCoeff F.u r) with hydef

  have hdig : ∀ n, ‖T.coeff y n‖ ≤ 1 := by
    intro n
    rw [hydef, T.coeff_ofCoeff]
    refine norm_le_one_of_forall_weight_le (n := n) fun ρ hρ0 hρ1 => ?_
    have hw := T.convergesAt_of_mem_int F.u_mem_int hρ0 hρ1
    have hW : gaussNorm (T.zcoeff F.u) ρ ≤ (1 : ℝ) ^ (p ^ F.a - 1) := by
      rw [T.gaussNorm_eq_one_of_mem_int F.u_mem_int F.norm_red_u hρ0 hρ1, one_pow]
    exact approxCoeff_weight_le ha hr hρ0 hρ1 hw zero_le_one hW n
  have hyint : y ∈ T.int := T.mem_int_iff.2 hdig

  have hy0 : T.red y = r 0 0 := by
    rw [← T.coeff_zero, hydef, T.coeff_ofCoeff]
    simp [approxCoeff, approx]
  have hr00 : r 0 0 ≠ 0 := hr0 0 0 rfl hw0
  have hroot := hr 0 0
  simp only [pow_zero, one_mul, add_zero] at hroot
  have hnorm : ‖r 0 0‖ = 1 := by
    have hle : ‖r 0 0‖ ≤ 1 := by rw [← hy0, ← T.coeff_zero]; exact hdig 0
    have hq1 : r 0 0 ^ (p ^ F.a - 1) = T.red F.u := by
      have : r 0 0 ^ p ^ F.a = r 0 0 ^ (p ^ F.a - 1) * r 0 0 := by
        rw [← pow_succ]; congr 1; omega
      rw [this] at hroot
      exact mul_right_cancel₀ hr00 (by linear_combination hroot)
    have h1 : ‖r 0 0‖ ^ (p ^ F.a - 1) = 1 := by rw [← norm_pow, hq1, F.norm_red_u]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  refine ⟨y, hyint, by rw [hy0, hnorm], ?_⟩

  have hall : ∀ n, F.φ y - F.u * y ∈ Ideal.span {T.π ^ n} := fun n => by
    have h1 : y - F.approx F.u r n ∈ Ideal.span {T.π ^ n} := by
      rw [F.approx_eq_finSum]; exact T.mk_sub_finSum_mem _ n
    have : F.φ y - F.u * y = (F.φ (F.approx F.u r n) - F.u * F.approx F.u r n) +
        (F.φ (y - F.approx F.u r n) - F.u * (y - F.approx F.u r n)) := by
      rw [map_sub]; ring
    rw [this]
    exact add_mem (approx_mem hr n) (sub_mem (F.φ_mem_span_pow h1) (Ideal.mul_mem_left _ _ h1))
  have h0 : F.φ y - F.u * y = 0 := T.eq_of_coeff_eq (funext fun n => by
    rw [T.coeff_zero_elem]; exact T.coeff_of_mem_span (hall (n + 1)) n le_rfl)
  exact sub_eq_zero.1 h0
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
