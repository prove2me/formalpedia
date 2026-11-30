-- Prove2me | solution 1 for GlobalTheory.T.finite_length_coinvariants_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:06.223257+00:00
-- url     : https://prove2.me/submissions/0cbc68a5-f8dd-4d4a-887c-04d6cce72ff1

import Mathlib
import Definitions.hex_49.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwap
import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Theorems.hex_51.hex_cb.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_Swap_coinv_swap_finiteLength
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (μ χ : kˣ →* ℂˣ), HasFiniteLength (coinv (omega b a μ⁻¹) (detChar b χ⁻¹)) → HasFiniteLength (coinv ((omega a b μ⁻¹).comp (MulEquiv.prodComm (M := GL b k) (N := GL a k)).toMonoidHom) (detChar b χ)) := by
  first | exact @GlobalTheory.CompanionTheory.ThetaGLLen.Swap.coinv_swap_finiteLength | exact GlobalTheory.CompanionTheory.ThetaGLLen.Swap.coinv_swap_finiteLength | (intros; apply GlobalTheory.CompanionTheory.ThetaGLLen.Swap.coinv_swap_finiteLength <;> assumption)
end _root_.GlobalTheory.T
