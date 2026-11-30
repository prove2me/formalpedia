-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.prod_eq_mpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:37.235426+00:00
-- url     : https://prove2.me/submissions/f8fe336f-cf75-411f-ac6b-9d4d2ebb7071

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
theorem _root_.solution {k : ℕ} (J : Fin k → Fin n) (ξ : 𝔼) :
    ∏ l, ((ξ (J l) : ℝ) : ℂ) = ((mpow (tupleCount J) ξ : ℝ) : ℂ) := by
  classical
  rw [mpow, Complex.ofReal_prod]
  push_cast
  rw [Finset.prod_comp (fun i => ((ξ i : ℝ) : ℂ)) J]
  apply Finset.prod_subset (subset_univ _)
  intro i _ hi
  have h0 : (univ.filter fun l => J l = i).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro l _ hl
    exact hi (mem_image.2 ⟨l, mem_univ _, hl⟩)
  simp [h0]
end GroundTheory.Automorphic.Sobolev
