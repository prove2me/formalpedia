-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_coe_intAt_ce57f0f16304
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:48:54.874972+00:00
-- url     : https://prove2.me/submissions/280809d4-5f48-4e13-a4a0-dd3efb1dfd18

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords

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
theorem _root_.solution (F : HermLattice K i) (w : Fin i → K) (hw : w ∈ F.lattice) (φ : dualLattice F) :
    algebraMap (𝓞 K) K (intAt F w hw φ) = (φ : Fin i → K) ⬝ᵥ w := rfl
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
