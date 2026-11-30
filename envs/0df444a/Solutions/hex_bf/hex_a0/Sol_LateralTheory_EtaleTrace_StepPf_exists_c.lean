-- Prove2me | solution 1 for LateralTheory.EtaleTrace.StepPf.exists_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:09.038147+00:00
-- url     : https://prove2.me/submissions/bf9605e9-d417-4185-a519-506882158dcb

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_8a.hex_1f.Def_Development_EtaleCohomology_EtaleTrace_StepPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.StepPf
namespace LateralTheory.EtaleTrace.StepPf
theorem _root_.solution {k K : Type} [Field k] [Infinite k] [Field K] [Algebra k K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) k) (hF0 : F ≠ 0) (a : Fin (n + 1) → K) (j0 : Fin (n + 1)) (ha : a j0 ≠ 0) :
    ∃ c : Fin (n + 1) → k, eval c F ≠ 0 ∧ c (Fin.last n) ≠ 0 ∧ ∑ j, a j * algebraMap k K (c j) ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k K, φ (a j0) ≠ 0 := by
    by_contra h
    push Not at h
    exact ha ((Module.forall_dual_apply_eq_zero_iff k (a j0)).mp h)
  set G : MvPolynomial (Fin (n + 1)) k := ∑ j, C (φ (a j)) * X j with hGdef
  have hG : ∀ c, eval c G = φ (∑ j, a j * algebraMap k K (c j)) := by
    intro c
    simp only [hGdef, map_sum, map_mul, eval_C, eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (a j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hG0 : G ≠ 0 := by
    intro h
    have := hG (Pi.single j0 1)
    rw [h] at this
    simp [Pi.single_apply] at this
    exact hφ this.symm
  have hP : F * X (Fin.last n) * G ≠ 0 := mul_ne_zero (mul_ne_zero hF0 (X_ne_zero _)) hG0
  obtain ⟨c, hc⟩ : ∃ c, eval c (F * X (Fin.last n) * G) ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun x => by simpa using h x)
  simp only [map_mul, eval_X] at hc
  refine ⟨c, ?_, ?_, ?_⟩
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  · intro h0
    apply right_ne_zero_of_mul hc
    rw [hG, h0, map_zero]
end LateralTheory.EtaleTrace.StepPf
