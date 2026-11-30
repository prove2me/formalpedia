-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.tMat_blockEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:38:49.856131+00:00
-- url     : https://prove2.me/submissions/3346c15c-3edd-437d-b20d-345022622212

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_c6.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (τ : Ψ) (a b : Fin q ⊕ Fin p) :
    tMat Ts τ (blockEquiv p q a) (blockEquiv p q b) =
      (Matrix.fromBlocks (Ts (.inr τ)) 0 0 (Ts (.inl τ)) : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) Ω) a b := by
  simp [tMat]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
