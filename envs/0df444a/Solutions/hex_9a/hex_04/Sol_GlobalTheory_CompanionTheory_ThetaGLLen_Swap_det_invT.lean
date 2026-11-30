-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.Swap.det_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:59:47.389053+00:00
-- url     : https://prove2.me/submissions/e9a21691-d02c-489b-ac93-cd6e802e4bdb

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_49.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen GlobalTheory.CompanionTheory.ThetaGLLen.Swap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ThetaGLLen.Swap
theorem _root_.solution (g : GL a k) :
    GeneralLinearGroup.det (invT a g) = (GeneralLinearGroup.det g)⁻¹ := by
  rw [← map_inv]
  refine Units.ext ?_
  show ((g⁻¹).valᵀ).det = ((g⁻¹ : GL a k).val).det
  rw [det_transpose]
end GlobalTheory.CompanionTheory.ThetaGLLen.Swap
