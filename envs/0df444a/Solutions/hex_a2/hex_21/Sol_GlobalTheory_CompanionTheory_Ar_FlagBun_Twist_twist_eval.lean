-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.twist_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:15.610321+00:00
-- url     : https://prove2.me/submissions/ee1b9781-ac19-4ecd-9fbf-fc42532fae0f

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution (a x₀ y : Ω) (d M : ℕ) (β : Module.Dual Ω E) (e : E) :
    ((a * x₀ ^ (d + 1)) ^ M • β) e / y ^ ((d + 1) * M) = (a * x₀ ^ (d + 1) / y ^ (d + 1)) ^ M * β e := by
  rw [LinearMap.smul_apply, smul_eq_mul, div_pow, pow_mul y]
  ring
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
