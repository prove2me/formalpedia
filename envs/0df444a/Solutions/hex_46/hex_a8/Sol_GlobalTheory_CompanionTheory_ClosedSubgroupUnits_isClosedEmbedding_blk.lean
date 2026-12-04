-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ClosedSubgroupUnits.isClosedEmbedding_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:10:06.89747+00:00
-- url     : https://prove2.me/submissions/4b8b99b1-4738-4274-9317-21cfe71e3c54

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_97.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothLogMemLieAlg
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_unblk_blk
import Theorems.hex_75.hex_dd.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_continuous_blk
import Theorems.hex_56.hex_b8.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_continuous_unblk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open scoped Manifold ContDiff Topology
open MeasureTheory Set GroundTheory.Automorphic
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClosedSubgroupUnits
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
namespace GlobalTheory.CompanionTheory.ClosedSubgroupUnits
theorem _root_.solution (e : n ⊕ n ≃ Fin m) : Topology.IsClosedEmbedding (blk e) :=
  Function.LeftInverse.isClosedEmbedding (f := unblk e) (unblk_blk e) (continuous_unblk e)
    (continuous_blk e)
end GlobalTheory.CompanionTheory.ClosedSubgroupUnits
