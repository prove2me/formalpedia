-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy.stepOf_eq_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:30.674596+00:00
-- url     : https://prove2.me/submissions/893c0283-5ddc-4c4d-b5fe-226890e67d0e

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_2f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelDyWeights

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
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
variable {Ψ : Type} {p q : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
theorem _root_.solution (τ τ' : Ψ) (i : Fin (p + q)) (a : Fin (rk Ψ p q (.inr τ'))) :
    stepOf Ψ p q (τ, i) = ⟨.inr τ', a⟩ ↔ τ = τ' ∧ (i : ℕ) = p + a := by
  delta stepOf
  dsimp only
  split_ifs with hi
  · constructor
    · intro e
      exact absurd (Sigma.mk.inj_iff.mp e).1 Sum.inl_ne_inr
    · rintro ⟨-, h2⟩
      exfalso
      omega
  · constructor
    · intro e
      rcases Sigma.mk.inj_iff.mp e with ⟨h1, h2⟩
      cases h1
      have h3 : (i : ℕ) - p = a := congrArg Fin.val (eq_of_heq h2)
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h2⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (show (i : ℕ) - p = a by omega)))
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
