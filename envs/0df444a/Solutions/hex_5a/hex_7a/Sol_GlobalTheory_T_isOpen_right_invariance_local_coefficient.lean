-- Prove2me | solution 1 for GlobalTheory.T.isOpen_right_invariance_local_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:25.31168+00:00
-- url     : https://prove2.me/submissions/45a2f416-6f65-4571-b9b7-739da4f22702

import Mathlib
import Definitions.hex_b7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceLocalCoefficient
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_6a.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceLocalCoefficientStatement
import Theorems.hex_e7.hex_7b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_EcSmooth_isOpen_eC_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (ψ : AddChar k Circle) (τ : MRep k (i + 1)) (σ : GRep k (t + 1)) (f : XS τ σ), IsOpen {g : Mir k ((i + 1) + t) | ∀ m, eC ψ f (m * g) = eC ψ f m} := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.EcSmooth.isOpen_eC_invariant | exact GlobalTheory.CompanionTheory.BZPhiPG.EcSmooth.isOpen_eC_invariant | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.EcSmooth.isOpen_eC_invariant <;> assumption)
end _root_.GlobalTheory.T
