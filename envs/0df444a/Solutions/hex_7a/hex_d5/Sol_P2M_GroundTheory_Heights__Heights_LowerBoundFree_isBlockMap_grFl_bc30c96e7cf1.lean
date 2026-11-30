-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_isBlockMap_grFl_bc30c96e7cf1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:38:18.370978+00:00
-- url     : https://prove2.me/submissions/839d0f0e-ec20-4c74-a763-74c30e64f061

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    IsBlockMap (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN) := by
  have hκ : Function.Injective (grFlKappa Ψ N j hj hjN) := fun t t' h =>
    (Fintype.equivFin Ψ).symm.injective (congrArg Prod.fst h)
  refine ⟨hκ, ?_, fun _ => rfl, ?_⟩
  · rintro ⟨t, I⟩ ⟨t', I'⟩ h
    simp only [grFlV, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hκ h1
    obtain rfl := plToIncr_injective _ _ (eq_of_heq h2)
    rfl
  · rintro ⟨q, A⟩ ⟨t, rfl⟩
    obtain ⟨I, hI⟩ := plToIncr_surjective (m := N - j) (N := N)
      (s := ((grFlKappa Ψ N j hj hjN t).2 : ℕ) + 1) (by show j - 1 + 1 = j; omega) (by omega) A
    exact ⟨⟨t, I⟩, congrArg (Sigma.mk _) hI⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree
