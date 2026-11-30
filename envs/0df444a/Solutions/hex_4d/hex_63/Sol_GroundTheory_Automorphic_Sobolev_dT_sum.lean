-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:21:33.530708+00:00
-- url     : https://prove2.me/submissions/5c28e434-49ea-4c86-88b3-4ef27a7e94f5

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_b2.hex_1a.Thm_GroundTheory_Automorphic_Sobolev_contDiffAt_nat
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
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {ι : Type*} (s : Finset ι) (F : ι → 𝔼 → ℂ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i))
    {k : ℕ} (v : Fin k → 𝔼) :
    dT v (fun y ↦ ∑ i ∈ s, F i y) = fun x ↦ ∑ i ∈ s, dT v (F i) x := by
  funext x
  have h : (fun y ↦ ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    funext y
    simp
  rw [dT, h, iteratedFDeriv_sum_apply (fun i hi ↦ contDiffAt_nat (hF i hi) k x)]
  simp [dT]
end GroundTheory.Automorphic.Sobolev
