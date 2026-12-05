-- Prove2me | solution 1 for WeilConjectures.Etale.nontrivial_field_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:20.955157+00:00
-- url     : https://prove2.me/submissions/346621ba-e5ef-4b22-b534-1392eeef82b2

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nontrivial_field_tensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.Etale

/-- The fibre of a finite flat algebra at a field is nonzero -/
theorem _root_.solution (BF E Fd : Type) [CommRing BF] [IsDomain BF] [CommRing E]
    [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Module.Flat BF E] [Field Fd] [Algebra BF Fd] :
    Nontrivial (Fd ⊗[BF] E) := by
  classical
  haveI : FaithfulSMul BF E := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  have hinj : Function.Injective (algebraMap BF E) := FaithfulSMul.algebraMap_injective BF E
  set p := RingHom.ker (algebraMap BF Fd)
  haveI hp : p.IsPrime := RingHom.ker_isPrime _
  haveI : Algebra.IsIntegral BF E := Algebra.IsIntegral.of_finite BF E
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal E)
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  let R₀ := BF ⧸ p
  letI : Algebra R₀ Fd := (Ideal.Quotient.lift p (algebraMap BF Fd) fun a ha ↦ ha).toAlgebra
  letI : Algebra R₀ (E ⧸ P) := (Ideal.quotientMap P (algebraMap BF E) hPp.ge).toAlgebra
  haveI : IsScalarTower BF R₀ Fd := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower BF R₀ (E ⧸ P) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h1 : Function.Injective (algebraMap R₀ Fd) := by
    change Function.Injective (Ideal.Quotient.lift p (algebraMap BF Fd) _)
    exact RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have h2 : Function.Injective (algebraMap R₀ (E ⧸ P)) := by
    change Function.Injective (Ideal.quotientMap P (algebraMap BF E) hPp.ge)
    exact Ideal.quotientMap_injective' hPp.le
  haveI : Nontrivial (Fd ⊗[R₀] (E ⧸ P)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R₀ Fd (E ⧸ P) h1 h2
  let f : Fd ⊗[BF] E →ₐ[BF] Fd ⊗[R₀] (E ⧸ P) :=
    (Algebra.TensorProduct.mapOfCompatibleSMul R₀ BF BF Fd (E ⧸ P)).comp
      (Algebra.TensorProduct.map (AlgHom.id BF Fd) (Ideal.Quotient.mkₐ BF P))
  exact f.toRingHom.domain_nontrivial

end WeilConjectures.Etale
end

end
