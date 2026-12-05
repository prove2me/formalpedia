-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.Normalization.finiteNormalization_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:33.998765+00:00
-- url     : https://prove2.me/submissions/52063498-8b18-4b2a-8c60-f37d88ed3a48

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.Normalization.finiteNormalization_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Finite normalization is invariant under ring isomorphism -/
theorem _root_.solution {B B' : Type} [CommRing B] [IsDomain B] [CommRing B']
    [IsDomain B'] (e : B ≃+* B') (h : FiniteNormalization B') : FiniteNormalization B := by
  unfold FiniteNormalization at *
  let φ : FractionRing B ≃+* FractionRing B' := IsFractionRing.ringEquivOfRingEquiv e
  have hφ : ∀ b : B, φ (algebraMap B (FractionRing B) b) = algebraMap B' (FractionRing B') (e b) :=
    fun b ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap e b
  have hφ' : ∀ b' : B', φ.symm (algebraMap B' (FractionRing B') b') =
      algebraMap B (FractionRing B) (e.symm b') := fun b' ↦ by
    rw [RingEquiv.symm_apply_eq, hφ, RingEquiv.apply_symm_apply]
  have h1 : ∀ x : FractionRing B, IsIntegral B x → IsIntegral B' (φ x) := fun x hx ↦
    IsIntegral.map_of_comp_eq e.toRingHom φ.toRingHom (RingHom.ext fun b ↦ (hφ b).symm) hx
  have h2 : ∀ y : FractionRing B', IsIntegral B' y → IsIntegral B (φ.symm y) := fun y hy ↦
    IsIntegral.map_of_comp_eq e.symm.toRingHom φ.symm.toRingHom
      (RingHom.ext fun b' ↦ (hφ' b').symm) hy
  let e₂ : integralClosure B' (FractionRing B') ≃+* integralClosure B (FractionRing B) :=
    { toFun y := ⟨φ.symm y, h2 _ y.2⟩
      invFun x := ⟨φ x, h1 _ x.2⟩
      left_inv y := Subtype.ext (φ.apply_symm_apply y)
      right_inv x := Subtype.ext (φ.symm_apply_apply x)
      map_mul' x y := Subtype.ext (map_mul φ.symm (x : FractionRing B') y)
      map_add' x y := Subtype.ext (map_add φ.symm (x : FractionRing B') y) }
  have hfin : (algebraMap B' (integralClosure B' (FractionRing B'))).Finite :=
    RingHom.finite_algebraMap.mpr h
  have heq : algebraMap B (integralClosure B (FractionRing B)) =
      e₂.toRingHom.comp ((algebraMap B' (integralClosure B' (FractionRing B'))).comp
        e.toRingHom) := by
    ext b
    change algebraMap B (FractionRing B) b = φ.symm (algebraMap B' (FractionRing B') (e b))
    rw [hφ', RingEquiv.symm_apply_apply]
  rw [← RingHom.finite_algebraMap, heq]
  exact (RingHom.Finite.of_surjective _ e₂.surjective).comp
    (hfin.comp (RingHom.Finite.of_surjective _ e.surjective))

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

end Core

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD
  IndEtaleQuot.noeth IndEtaleQuot.prime

end WeilConjectures.PoincareDuality.Normalization
end

end
