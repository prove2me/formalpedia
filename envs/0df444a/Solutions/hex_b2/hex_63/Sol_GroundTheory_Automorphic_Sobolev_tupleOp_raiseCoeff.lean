-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.tupleOp_raiseCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:32.392242+00:00
-- url     : https://prove2.me/submissions/5d6fe976-1d37-4818-bb24-df0993998153

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m m' : ℕ} (h : m ≤ m') (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ)
    (u : 𝔼 → ℂ) (x : 𝔼) : tupleOp m' (raiseCoeff m a) u x = tupleOp m a u x := by
  unfold tupleOp
  rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ h))]
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp [raiseCoeff, hk']
  · intro k _ hk
    have hk' : ¬ k ≤ m := fun h' => hk (mem_range.2 (Nat.lt_succ_of_le h'))
    simp [raiseCoeff, hk']
end GroundTheory.Automorphic.Sobolev
