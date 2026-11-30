-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.exists_bound_rightDeriv_comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:45.974698+00:00
-- url     : https://prove2.me/submissions/69b71168-2d53-4d5c-81b8-b890204bae5c

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Theorems.hex_b9.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_rightDeriv_comp_inv
import Theorems.hex_58.hex_71.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_rightDeriv_comp_inv_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Sobolev Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {h}
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {κ : G → ℂ}
    (hκ : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ κ) (hκc : HasCompactSupport κ)
    (X : 𝔤) : ∃ M, ∀ z, ‖h.rightDeriv X (fun w : G => κ w⁻¹) z‖ ≤ M := by
  have hDcs : HasCompactSupport (h.rightDeriv X fun w : G => κ w⁻¹) := by
    refine HasCompactSupport.intro (hκc.image continuous_inv) fun z hz => ?_
    refine rightDeriv_comp_inv_eq_zero (fun hk => hz ⟨z⁻¹, hk, inv_inv z⟩) X
  exact hDcs.exists_bound_of_continuous (continuous_rightDeriv_comp_inv hκ X)
end GroundTheory.Automorphic.IsExpLieAlgebra
