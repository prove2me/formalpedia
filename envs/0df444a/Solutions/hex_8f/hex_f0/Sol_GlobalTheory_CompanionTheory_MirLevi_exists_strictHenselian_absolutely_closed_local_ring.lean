-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.exists_strictHenselian_absolutely_closed_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:13:28.384784+00:00
-- url     : https://prove2.me/submissions/02b59601-8d9c-41eb-aced-881689597168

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
import Theorems.hex_88.hex_96.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_periodic
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_support
import Theorems.hex_4c.hex_64.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_levi
import Theorems.hex_86.hex_7d.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_uv
import Theorems.hex_83.hex_e8.Thm_GlobalTheory_T_restriction_ball_indicator_span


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
open Classical
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (N : ℕ) (ρ : Representation ℂ (LH k (N + 1)) E) :
    ∃ T : cIndSpace (LH k (N + 1)) ρ →ₗ[ℂ] E,
      (∀ (a : Fin (N + 1) → k) (f), T (cInd (LH k (N + 1)) ρ (uv (N + 1) a) f) = ((ψ (a (Fin.last N)) : Circle) : ℂ) • T f) ∧
      (∀ (m : GL (Fin (N + 1)) k), m ∈ Mir k N → ∀ f, T (cInd (LH k (N + 1)) ρ (levi k (N + 1) m) f) =
        ((nabs k (Matrix.GeneralLinearGroup.det m) : ℝ) : ℂ) • ρ (lv k (N + 1) m) (T f)) ∧
      (∀ s : kˣ, (∀ a : Fin (N + 1) → k, Multiplicative.ofAdd a ∈ polyBall (k := k) (N + 1) s → ψ (a (Fin.last N)) = 1) →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : cIndSpace (LH k (N + 1)) ρ) (e : E),
          (∀ v, restr ρ b v = if Multiplicative.ofAdd v ∈ polyBall (k := k) (N + 1) s then e else 0) → T b = c • e) :=
  GlobalTheory.T.restriction_ball_indicator_span k ψ hψ N _ E (restr ρ) (restr_periodic ρ) (restr_support ρ)
    (fun a f => cInd (LH k (N + 1)) ρ (uv (N + 1) a) f) (fun a f v => restr_uv ρ a f v)
    (fun m f => cInd (LH k (N + 1)) ρ (levi k (N + 1) m) f) (fun m => ρ (lv k (N + 1) m))
    (fun m f v => restr_levi ρ m f v)
end GlobalTheory.CompanionTheory.MirLevi
