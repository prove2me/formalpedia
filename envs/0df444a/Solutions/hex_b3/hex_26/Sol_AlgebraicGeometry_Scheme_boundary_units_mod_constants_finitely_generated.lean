-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.boundary_units_mod_constants_finitely_generated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:38.429147+00:00
-- url     : https://prove2.me/submissions/0bdf2393-0d8c-4cdc-8025-0dc3cf97ca8a

import Mathlib
import Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration
import Theorems.hex_3d.hex_33.Thm_AlgebraicGeometry_Scheme_boundary_order_kernel_eq_constant_units

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.boundary_units_mod_constants_finitely_generated`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Opposite
open AlgebraicGeometry.Scheme.BoundaryUnits

namespace AlgebraicGeometry.Scheme

private theorem group_fg_of_injects_integer_lattice
    (J Q : Type u) [hJ : Finite J] [hQ : Group Q] (hcQ : ∀ a b : Q, a * b = b * a)
    (φ : Q →* Multiplicative (J → ℤ)) (hφ : Function.Injective φ) :
    Group.FG Q := by
  letI : CommGroup Q := { hQ with mul_comm := hcQ }
  let ψ : Additive Q →+ (J → ℤ) := MonoidHom.toAdditiveLeft φ
  have hψ : Function.Injective ψ := by
    intro a b h
    apply Additive.toMul.injective
    exact hφ h
  letI hmod : Module.Finite ℤ (Additive Q) :=
    Module.Finite.of_injective ψ.toIntLinearMap hψ
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hmod)

private theorem boundaryIndex_finite
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens) :
    Finite (BoundaryIndex X U) := by
  have hfinite : (genericPoints ↥((U : Set X)ᶜ)).Finite :=
    genericPoints.finite (NoetherianSpace.finite_irreducibleComponents
      (α := ↥((U : Set X)ᶜ)))
  letI hGeneric : Finite (genericPoints ↥((U : Set X)ᶜ)) := hfinite.to_subtype
  apply Finite.of_injective (fun z : BoundaryIndex X U => ⟨z.1, z.2.1⟩ :
    BoundaryIndex X U → genericPoints ↥((U : Set X)ᶜ))
  intro a b hab
  simp only [Subtype.mk.injEq] at hab
  exact Subtype.ext hab

private theorem orderMap_ker_eq_constants
    (k : Type u) [hField : Field k] [hAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (c : X ⟶ Spec (CommRingCat.of k)) [hProper : IsProper c]
    (U : X.Opens) [hNonempty : Nonempty U] :
    (orderMap X U).ker = constantUnits k X c U := by
  ext f
  change orderMap X U f = 1 ↔ f ∈ constantUnits k X c U
  have hkernel := boundary_order_kernel_eq_constant_units k X hNormal c U f
  constructor
  · intro hf
    apply (show ∃ a : kˣ, Units.map (constantsRingHom k X c U).toMonoidHom a = f from ?_)
    apply hkernel.mp
    intro z hz hdim
    have hz0 := congrFun (congrArg Multiplicative.toAdd hf) ⟨z, hz, hdim⟩
    exact hz0
  · intro hf
    obtain ⟨a, ha⟩ := hf
    have hz := hkernel.mpr ⟨a, ha⟩
    apply Multiplicative.toAdd.injective
    funext z
    exact hz z.1 z.2.1 z.2.2

/-- Units on an open of a normal proper variety modulo constants form a finitely generated group -/
theorem _root_.solution
    (k : Type u) [hField : Field k] [hAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (c : X ⟶ Spec (CommRingCat.of k)) [hProper : IsProper c]
    (U : X.Opens) [hNonempty : Nonempty U] :
    Finite (BoundaryIndex X U) ∧
    ∃ φ : (Γ(X, U)ˣ ⧸ constantUnits k X c U) →*
        Multiplicative (BoundaryIndex X U → ℤ),
      Function.Injective φ ∧
      (∀ f : Γ(X, U)ˣ, φ (QuotientGroup.mk f) = orderMap X U f) ∧
      Group.FG (Γ(X, U)ˣ ⧸ constantUnits k X c U) := by
  letI hJ : Finite (BoundaryIndex X U) := boundaryIndex_finite X hNormal U
  have hk := orderMap_ker_eq_constants k X hNormal c U
  let φ := QuotientGroup.lift (constantUnits k X c U) (orderMap X U) hk.ge
  have hφ : Function.Injective φ :=
    (QuotientGroup.injective_lift_iff _ (orderMap X U) hk.ge).2 hk.symm
  refine ⟨hJ, φ, hφ, ?_, group_fg_of_injects_integer_lattice _ _ (fun x y => mul_comm x y) φ hφ⟩
  intro f
  rfl

end AlgebraicGeometry.Scheme
end

end
