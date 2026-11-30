-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_image_eq_bf066ed7f80d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:46:22.195369+00:00
-- url     : https://prove2.me/submissions/83fd9862-a0a2-4722-84df-dbc9ab8ff100

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
import Theorems.hex_7b.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Targets_ImageCoord_mConeMap_rename_db2afe5839e4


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    imageZ (grFlV Ψ N j hj hjN) (PFl Ψ N) = mCoordIdeal (yFl Ψ N ∘ grFlV Ψ N j hj hjN) := by
  have hκ : Function.Injective (grFlKappa Ψ N j hj hjN) := fun a b h =>
    (Fintype.equivFin Ψ).symm.injective (congrArg Prod.fst h)
  ext F
  simp only [PFl, imageZ, mCoordIdeal, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, GroundTheory.Heights₂.Heights.Targets.ImageCoord.mConeMap_rename (grFlKappa Ψ N j hj hjN)
      (grFlV Ψ N j hj hjN) (fun _ => rfl) (yFl Ψ N) F]
  exact ⟨fun h => rename_injective _ hκ (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
