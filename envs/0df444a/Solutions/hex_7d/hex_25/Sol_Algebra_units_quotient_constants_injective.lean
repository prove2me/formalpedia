-- Prove2me | solution 1 for Algebra.units_quotient_constants_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:16.77139+00:00
-- url     : https://prove2.me/submissions/b0673ba5-d61a-48d3-8bb7-b9369a02315c

import Mathlib
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.units_quotient_constants_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace Algebra

/-- An injective ring map induces an injection on units modulo constants -/
theorem _root_.solution
    (k R S : Type u) [hk : CommRing k] [hR : CommRing R] [hS : CommRing S]
    (rho : R →+* S) (a : k →+* R) (b : k →+* S)
    (hinj : Function.Injective rho) (hconst : rho.comp a = b) :
    ∃ phi : (Rˣ ⧸ (Units.map a.toMonoidHom).range) →*
        (Sˣ ⧸ (Units.map b.toMonoidHom).range),
      Function.Injective phi ∧
      ∀ x : Rˣ, phi (QuotientGroup.mk x) =
        QuotientGroup.mk ((Units.map rho.toMonoidHom) x) := by
  let h : Rˣ →* Sˣ := Units.map rho.toMonoidHom
  let aUnits : kˣ →* Rˣ := Units.map a.toMonoidHom
  let bUnits : kˣ →* Sˣ := Units.map b.toMonoidHom
  have hh : Function.Injective h := by
    intro x y hxy
    apply Units.ext
    exact hinj (congrArg Units.val hxy)
  have hUnits : ∀ t : kˣ, h (aUnits t) = bUnits t := by
    intro t
    apply Units.ext
    exact congrArg (fun f : k →+* S => f (t : k)) hconst
  let N : Subgroup Rˣ := aUnits.range
  let P : Subgroup Sˣ := bUnits.range
  have hle : N ≤ P.comap h := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t, (hUnits t).symm⟩
  have heq : P.comap h = N := by
    apply le_antisymm
    · intro x hx
      obtain ⟨t, ht⟩ := hx
      exact ⟨t, (hh (ht.symm.trans (hUnits t).symm)).symm⟩
    · exact hle
  let phi := QuotientGroup.map N P h hle
  have hphi : Function.Injective phi := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, heq,
      QuotientGroup.map_mk'_self]
  exact ⟨phi, hphi, fun x => rfl⟩

end Algebra
end

end
