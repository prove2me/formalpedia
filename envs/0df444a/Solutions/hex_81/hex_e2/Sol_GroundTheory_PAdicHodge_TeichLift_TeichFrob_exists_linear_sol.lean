-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_linear_sol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:49.233736+00:00
-- url     : https://prove2.me/submissions/5cd14b6f-7388-4128-90ea-63ca433e7c48

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Theorems.hex_bb.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linApprox_eq_finSum
import Theorems.hex_9c.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linApprox_mem
import Theorems.hex_2e.hex_65.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linCoeff_weight_le
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_37.hex_5f.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_of_mem_span
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_08.hex_87.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_coeff_eq
import Theorems.hex_ba.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_mk_sub_finSum_mem
import Theorems.hex_17.hex_bb.Thm_GroundTheory_PAdicHodge_exists_root_of_isAlgClosed
import Theorems.hex_ab.hex_c9.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob}
variable (F)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) {α : Γ} (hα : α ∈ T.int)
    (hα1 : ‖T.red α‖ = 1) (γ y : Γ) :
    ∃ x : Γ, α * F.φ x - γ * x = y ∧ ∀ ρ Y : ℝ, 0 < ρ → ρ < 1 →
      ConvergesAt (T.zcoeff γ) ρ → ConvergesAt (T.zcoeff y) ρ → 0 ≤ Y →
      gaussNorm (T.zcoeff γ) ρ ≤ Y ^ (p ^ F.a - 1) → gaussNorm (T.zcoeff y) ρ ≤ Y ^ p ^ F.a →
      ∀ n : ℕ, ‖T.coeff x n‖ * ρ ^ n ≤ Y := by
  have hq := F.two_le_q ha
  have hc0 : ∀ n : ℕ, T.red α * T.red F.u ^ n ≠ 0 := fun n => by
    refine mul_ne_zero (norm_ne_zero_iff.1 (by rw [hα1]; exact one_ne_zero))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [F.norm_red_u]; exact one_ne_zero)))
  choose r hr _ using fun (n : ℕ) (e : L) => exists_root_of_isAlgClosed hq (hc0 n) (T.red γ) e
  refine ⟨T.ofCoeff (F.linCoeff α γ y r), ?_, fun ρ Y hρ0 hρ1 hγ hy hY hγY hyY n => ?_⟩
  · set x := T.ofCoeff (F.linCoeff α γ y r)
    have hall : ∀ n, α * F.φ x - γ * x - y ∈ Ideal.span {T.π ^ n} := fun n => by
      have h1 : x - F.linApprox α γ y r n ∈ Ideal.span {T.π ^ n} := by
        rw [F.linApprox_eq_finSum]; exact T.mk_sub_finSum_mem _ n
      have : α * F.φ x - γ * x - y = (α * F.φ (F.linApprox α γ y r n) - γ * F.linApprox α γ y r n - y) +
          (α * F.φ (x - F.linApprox α γ y r n) - γ * (x - F.linApprox α γ y r n)) := by
        rw [map_sub]; ring
      rw [this]
      exact add_mem (linApprox_mem hr n)
        (sub_mem (Ideal.mul_mem_left _ _ (F.φ_mem_span_pow h1)) (Ideal.mul_mem_left _ _ h1))
    have h0 : α * F.φ x - γ * x - y = 0 := T.eq_of_coeff_eq (funext fun n => by
      rw [T.coeff_zero_elem]; exact T.coeff_of_mem_span (hall (n + 1)) n le_rfl)
    exact sub_eq_zero.1 h0
  · rw [T.coeff_ofCoeff]
    exact linCoeff_weight_le ha hα hr hα1 hρ0 hρ1 hγ hy hY hγY hyY n
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
