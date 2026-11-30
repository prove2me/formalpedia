-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.smooth_rho0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:51.120137+00:00
-- url     : https://prove2.me/submissions/d457ae8e-8e5f-4073-a6af-aa26e30dc706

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
import Theorems.hex_19.hex_c9.Thm_GlobalTheory_CompanionTheory_MirLevi_smooth_pg
import Theorems.hex_78.hex_23.Thm_GlobalTheory_CompanionTheory_MirLevi_smooth_mirabolic_zero
import Theorems.hex_25.hex_7f.Thm_GlobalTheory_CompanionTheory_MirLevi_sm_tw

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
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
variable {t : ℕ} (τ : MRep k 0) (σ : GRep k (t + 1))
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (hσ : IsSmooth σ.ρ) : IsSmooth (rho0 τ σ) := smooth_pg 0 (t + 1) _ _ (smooth_mirabolic_zero _) (sm_tw hσ _)
end GlobalTheory.CompanionTheory.MirLevi
