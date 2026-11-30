-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_dual_of_mem_ann_a09999e6b78a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:05.387187+00:00
-- url     : https://prove2.me/submissions/89c3b11a-60ad-4d5f-9313-12d04895ce8d

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
import Theorems.hex_fc.hex_80.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_of_mem_ann_ed6cd613a91d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {c : 𝓞 K} (hc : c ∈ ann F'.lattice y)
    {φ : Fin i → K} (hφ : φ ∈ dualLattice F') : algebraMap (𝓞 K) K c • φ ∈ dualLattice F := by
  intro x hx
  rw [smul_dotProduct, ← dotProduct_smul, algebraMap_smul]
  exact hφ _ (smul_mem_of_mem_ann hle hcov hyF hy hc hx)
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
