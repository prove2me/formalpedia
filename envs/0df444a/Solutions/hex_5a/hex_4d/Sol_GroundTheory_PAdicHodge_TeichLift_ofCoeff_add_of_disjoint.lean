-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ofCoeff_add_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:42.490438+00:00
-- url     : https://prove2.me/submissions/11de5e64-1ae3-4881-a5de-625b0e4ba209

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_37.hex_5f.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_of_mem_span
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_08.hex_87.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_coeff_eq
import Theorems.hex_ba.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_mk_sub_finSum_mem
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {f g : ℕ → L} (h : ∀ n, f n = 0 ∨ g n = 0) :
    T.ofCoeff f + T.ofCoeff g = T.ofCoeff (f + g) := by
  have hfin : ∀ n, T.finSum f n + T.finSum g n = T.finSum (f + g) n := fun n => by
    simp only [finSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with hi | hi <;> simp [hi]
  have hall : ∀ n, T.ofCoeff f + T.ofCoeff g - T.ofCoeff (f + g) ∈ Ideal.span {T.π ^ n} := by
    intro n
    have : T.ofCoeff f + T.ofCoeff g - T.ofCoeff (f + g) = (T.ofCoeff f - T.finSum f n) +
        (T.ofCoeff g - T.finSum g n) - (T.ofCoeff (f + g) - T.finSum (f + g) n) := by
      rw [← hfin n]; ring
    rw [this]
    exact sub_mem (add_mem (T.mk_sub_finSum_mem f n) (T.mk_sub_finSum_mem g n))
      (T.mk_sub_finSum_mem _ n)
  have h0 : T.ofCoeff f + T.ofCoeff g - T.ofCoeff (f + g) = 0 := T.eq_of_coeff_eq (funext fun n => by
    rw [T.coeff_zero_elem]; exact T.coeff_of_mem_span (hall (n + 1)) n le_rfl)
  exact sub_eq_zero.1 h0
end GroundTheory.PAdicHodge.TeichLift
