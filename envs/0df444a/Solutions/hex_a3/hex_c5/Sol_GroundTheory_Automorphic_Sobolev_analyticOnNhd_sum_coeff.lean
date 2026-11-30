-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOnNhd_sum_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:46.397716+00:00
-- url     : https://prove2.me/submissions/b109a945-5dd5-4da4-8f60-0fe33e2850cb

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
theorem _root_.solution {ι : Type*} (s : Finset ι) {Ω : Set 𝔼}
    {a : ι → (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ}
    (ha : ∀ i ∈ s, ∀ k J, AnalyticOnNhd ℝ (a i k J) Ω) (k : ℕ) (J : Fin k → Fin n) :
    AnalyticOnNhd ℝ ((∑ i ∈ s, a i) k J) Ω := by
  have e : (∑ i ∈ s, a i) k J = ∑ i ∈ s, a i k J := by simp only [Finset.sum_apply]
  rw [e]
  exact Finset.analyticOnNhd_sum s fun i hi => ha i hi k J
end GroundTheory.Automorphic.Sobolev
