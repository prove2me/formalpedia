-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_flagMinor_eq_yFl_ceb2d36e0285
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:01:54.192074+00:00
-- url     : https://prove2.me/submissions/2f8af791-2110-4747-ae9f-83023c46d481

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Theorems.hex_bd.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_yFl_eq_9a7aa22d4731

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
variable (Ψ : Type) (N : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
theorem _root_.solution (τ : Ψ) (i : Fin (N - 1)) (S : PluckerBlocks N N i) :
    flagMinor (genMatFr ℚ Ψ N τ) i S = yFl Ψ N ⟨(τ, i), ⟨S.1.orderEmbOfFin S.2, (S.1.orderEmbOfFin S.2).strictMono⟩⟩ := by
  rw [yFl_eq, flagMinor]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
