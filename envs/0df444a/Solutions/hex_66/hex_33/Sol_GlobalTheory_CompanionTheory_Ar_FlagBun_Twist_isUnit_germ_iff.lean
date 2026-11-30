-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.isUnit_germ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:19:01.015574+00:00
-- url     : https://prove2.me/submissions/4cabd5ab-b33f-442b-ac6e-c848502ded70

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
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution (h : IsCptGen ξ) {U : X.Opens} (θ : Γ(X, U) →+* Ω)
    (hθ : ∀ (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)), genMap ξ q ((X.presheaf.germ U q.1 hq).hom r) = θ r)
    (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)) :
    IsUnit ((X.presheaf.germ U q.1 hq).hom r) ↔ unitAt ξ q (θ r) := by
  constructor
  · intro hu
    obtain ⟨u, hu⟩ := hu
    have e1 : θ r * genMap ξ q (u⁻¹ : (X.presheaf.stalk q.1)ˣ).1 = 1 := by
      rw [← hθ q hq r, ← hu, ← map_mul, Units.mul_inv, map_one]
    have e0 : θ r ≠ 0 := left_ne_zero_of_mul_eq_one e1
    exact ⟨e0, ⟨_, hθ q hq r⟩, ⟨_, eq_inv_of_mul_eq_one_right e1⟩⟩
  · rintro ⟨h0, -, ⟨y, hy⟩⟩
    refine IsUnit.of_mul_eq_one y (h.inj q ?_)
    rw [map_mul, hθ q hq r, hy, map_one, mul_inv_cancel₀ h0]
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
