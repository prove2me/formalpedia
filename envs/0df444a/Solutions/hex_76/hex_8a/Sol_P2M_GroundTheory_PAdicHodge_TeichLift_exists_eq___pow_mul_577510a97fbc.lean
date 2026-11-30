-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:43.606183+00:00
-- url     : https://prove2.me/submissions/fb0ffbf2-5a81-41f8-a7e3-3892bb48139c

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_08.hex_87.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_coeff_eq
import Theorems.hex_3f.hex_d8.Thm_GroundTheory_PAdicHodge_TeichLift_sub_partialSum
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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : Γ} (hx : x ≠ 0) :
    ∃ (m : ℕ) (x' : Γ), x = T.π ^ m * x' ∧ T.red x' ≠ 0 ∧
      T.zcoeff x' = fun j => T.zcoeff x (j + m) := by
  classical
  have hex : ∃ n, T.coeff x n ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx (T.eq_of_coeff_eq (funext fun n => by rw [h n, coeff_zero_elem]))
  set m := Nat.find hex
  have hlt : ∀ i < m, T.coeff x i = 0 := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hps : T.partialSum x m = 0 := by
    simp only [partialSum, finSum]
    exact Finset.sum_eq_zero fun i hi => by rw [hlt i (Finset.mem_range.1 hi), map_zero, mul_zero]
  have heq : x = T.π ^ m * T.tail^[m] x := by
    have := T.sub_partialSum x m; rwa [hps, sub_zero] at this
  refine ⟨m, T.tail^[m] x, heq, Nat.find_spec hex, ?_⟩
  funext j
  conv_rhs => rw [heq]
  exact (T.zcoeff_π_pow_mul m _ j).symm
end GroundTheory.PAdicHodge.TeichLift
