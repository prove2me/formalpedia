-- Prove2me | solution 1 for GlobalTheory.T.phi_product_rank_zero_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:07.703228+00:00
-- url     : https://prove2.me/submissions/81ae3b00-640d-4553-ab68-84e21eb5a975

import Mathlib
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivial
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_a0.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivialStatement
import Theorems.hex_dd.hex_28.Thm_GlobalTheory_CompanionTheory_PhiGpZero_phiN_prodGPn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m : ℕ) (ρ : GRep k (m + 1)) (τ : MRep k 0) (h : (m + 1) + 0 = (m + 0) + 1), IsSmooth ρ.ρ → IsSmooth τ.ρ → Subsingleton (phiN ψ (mcast h (prodGPn ρ τ))).V := by
  first | exact @GlobalTheory.CompanionTheory.PhiGpZero.phiN_prodGPn_zero | exact GlobalTheory.CompanionTheory.PhiGpZero.phiN_prodGPn_zero | (intros; apply GlobalTheory.CompanionTheory.PhiGpZero.phiN_prodGPn_zero <;> assumption)
end _root_.GlobalTheory.T
