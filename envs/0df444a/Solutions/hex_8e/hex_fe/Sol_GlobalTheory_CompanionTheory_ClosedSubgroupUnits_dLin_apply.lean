-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ClosedSubgroupUnits.dLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:50.349449+00:00
-- url     : https://prove2.me/submissions/42624653-1b31-4a5b-a53f-22e7a04a090b

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_97.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothLogMemLieAlg
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage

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
theorem _root_.solution (e : n ⊕ n ≃ Fin m) (X : Matrix n n ℂ) : dLin e X = blk e (X, -Xᵀ) := rfl
end GlobalTheory.CompanionTheory.ClosedSubgroupUnits
