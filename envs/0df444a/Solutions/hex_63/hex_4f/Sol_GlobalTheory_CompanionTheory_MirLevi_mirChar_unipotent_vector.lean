-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.mirChar_unipotent_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:32.895208+00:00
-- url     : https://prove2.me/submissions/6e7b7ead-48b0-45a2-bf02-b98bf2f0e6cf

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (ψ : AddChar k Circle) (N : ℕ) (x : Fin (N + 1) → k) :
    (mirChar k ψ N ⟨uv (N + 1) x, uv_mem _ x⟩ : ℂˣ) = Circle.toUnits (ψ (x (Fin.last N))) :=
  mirChar_eq k ψ N _ (Multiplicative.ofAdd x) rfl
end GlobalTheory.CompanionTheory.MirLevi
