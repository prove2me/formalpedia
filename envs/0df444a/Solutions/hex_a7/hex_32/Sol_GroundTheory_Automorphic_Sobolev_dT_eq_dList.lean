-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_eq_dList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:41.620201+00:00
-- url     : https://prove2.me/submissions/bf9b3e58-6305-412c-9349-4bc59ecbd1df

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_e4.hex_f1.Thm_GroundTheory_Automorphic_Sobolev_dT_cons
import Theorems.hex_58.hex_c9.Thm_GroundTheory_Automorphic_Sobolev_dT_zero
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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∀ {k : ℕ} (v : Fin k → 𝔼), dT v f = dList (List.ofFn v) f
  | 0, v => by simp [dT_zero, dList]
  | k + 1, v => by
      have e : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := by
        rw [List.ofFn_succ]
        rfl
      rw [e]
      conv_lhs => rw [← Fin.cons_self_tail v]
      rw [dT_cons hf, solution hf (Fin.tail v)]
      rfl
end GroundTheory.Automorphic.Sobolev
