-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_finsetSum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:34:19.79099+00:00
-- url     : https://prove2.me/submissions/601ab1dc-2a74-4b7b-b690-b0140a694a1f

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_7a.hex_f0.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_zero_B
import Theorems.hex_ee.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → T.B) {ρ M : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ConvergesAt (T.coeffB (f i)) ρ ∧ gaussNorm (T.coeffB (f i)) ρ ≤ M) :
    ConvergesAt (T.coeffB (∑ i ∈ s, f i)) ρ ∧ gaussNorm (T.coeffB (∑ i ∈ s, f i)) ρ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, T.coeffB_zero_B]
    exact ⟨convergesAt_zero, by simp [gaussNorm, hM]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨h3, h4⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨h5, h6⟩ := T.convergesAt_coeffB_add hρ0 hρ1 h1 h3
    exact ⟨h5, h6.trans (max_le h2 h4)⟩
end GroundTheory.PAdicHodge.TeichLift
