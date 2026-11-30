-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.ev_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:50:05.931046+00:00
-- url     : https://prove2.me/submissions/11451c99-d000-42e7-86f1-dbf9b67ac8d9

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle}
variable (ψ)
namespace GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
theorem _root_.solution {n : ℕ} {x a : Multiplicative (Fin n → k)} (h : chi k ψ a.toAdd x = 1) :
    ev ψ x a = 1 := by
  unfold ev
  rw [h, inv_one, Units.val_one]
end GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
