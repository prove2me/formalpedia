-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.filt_finiteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:41:21.919112+00:00
-- url     : https://prove2.me/submissions/b2afc8fb-f291-400f-999b-a5216ed9622e

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
import Theorems.hex_54.hex_e6.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_coinv_of_subsingleton
import Theorems.hex_2b.hex_06.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_stratum_finiteLength
import Theorems.hex_d1.hex_15.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OpenClosedSequences_ker_resFilt
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OpenClosedSequences_resFilt_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ee.hex_e9.Thm_GlobalTheory_T_finite_length_coinvariants_exact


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
namespace GlobalTheory.CompanionTheory.ThetaGLLen
theorem _root_.solution (hI : InductionFiniteLength k) {μ : kˣ →* ℂˣ} (hμ : IsSmoothChar μ)
    (ψ : GL a k →* ℂˣ) (N : ℕ) (j κ : ℕ) (h : κ + j = N) :
    HasFiniteLength (coinv (filt a b μ (Set.Iio N) κ).toRepresentation ψ) := by
  induction j generalizing κ with
  | zero =>
    obtain rfl : κ = N := h
    have : Subsingleton (filt a b μ (Set.Iio κ) κ).toSubmodule :=
      ⟨fun f g => Subtype.ext (Subtype.ext (funext fun x =>
        (f.2 x x.2).trans (g.2 x x.2).symm))⟩
    exact coinv_of_subsingleton _ _
  | succ j ih =>
    have hs : ∀ r, r ∈ ({κ} : Set ℕ) ↔ κ ≤ r ∧ r < κ + 1 := fun r => by
      rw [Set.mem_singleton_iff]; omega
    have hmn : κ + 1 ≤ N := by omega
    have hle : (filt a b μ (Set.Iio N) (κ + 1)).toSubmodule ≤ (filt a b μ (Set.Iio N) κ).toSubmodule :=
      fun Φ hΦ x hx => hΦ x (Nat.lt_succ_of_lt hx)
    let i : (filt a b μ (Set.Iio N) (κ + 1)).toRepresentation.IntertwiningMap
        (filt a b μ (Set.Iio N) κ).toRepresentation :=
      ⟨Submodule.inclusion hle, fun g => by ext; rfl⟩
    refine GlobalTheory.T.finite_length_coinvariants_exact _ _ _ _ _ _ _ _ i (resFilt μ hmn hs) (resFilt_surjective μ hmn hs) (fun Φ => ?_) ψ
      (ih (κ + 1) (by omega)) (stratum_finiteLength hI hμ κ ψ)
    constructor
    · intro h0
      have := (ker_resFilt μ hmn hs Φ).1 h0
      exact ⟨⟨Φ.1, this⟩, rfl⟩
    · rintro ⟨Ψ, rfl⟩
      exact (ker_resFilt μ hmn hs _).2 Ψ.2
end GlobalTheory.CompanionTheory.ThetaGLLen
