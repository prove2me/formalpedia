-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.isSec_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:10.004196+00:00
-- url     : https://prove2.me/submissions/518a723c-1b23-423d-9f3a-4955f2af94ae

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_isSec_one_apply
import Theorems.hex_19.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_IsSec_mul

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
theorem _root_.solution (j : κ) (e : ℕ) : IsSec x e (x j ^ e) := by
  induction e with
  | zero =>
    intro c' _
    simp
  | succ e ih =>
    rw [pow_succ]
    exact ih.mul (isSec_one_apply j)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
