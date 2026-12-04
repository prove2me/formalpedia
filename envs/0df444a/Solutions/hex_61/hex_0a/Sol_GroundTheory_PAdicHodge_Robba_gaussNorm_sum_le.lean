-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.gaussNorm_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:47:54.697301+00:00
-- url     : https://prove2.me/submissions/f4550803-09d2-4647-a24e-212ba294e238

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_ee.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_zero
import Theorems.hex_d1.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_zero
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_40.hex_6e.Thm_GroundTheory_PAdicHodge_Robba_convergesAt_add
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {ι : Type*} (s : Finset ι) (y : ι → Robba K) {ρ C : ℝ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hc : ∀ i ∈ s, ConvergesAt (y i).coeff ρ)
    (h : ∀ i ∈ s, gaussNorm (y i).coeff ρ ≤ C) :
    ConvergesAt (∑ i ∈ s, y i).coeff ρ ∧ gaussNorm (∑ i ∈ s, y i).coeff ρ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussNorm_zero, hC, convergesAt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨ic, ib⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ca := hc a (Finset.mem_insert_self a s)
    exact ⟨convergesAt_add hρ ca ic, (gaussNorm_add_le' hρ ca ic).trans
      (max_le (h a (Finset.mem_insert_self a s)) ib)⟩
end GroundTheory.PAdicHodge.Robba
