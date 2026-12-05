-- Prove2me | solution 1 for WeilConjectures.Etale.B7.ext_top_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:12.562+00:00
-- url     : https://prove2.me/submissions/6360991b-71df-4272-86ca-d31af8bf44d9

import Mathlib
import Definitions.hex_06.hex_52.Def_WeilConjectures_Etale_QuotientDomainVanishingHeavy
import Theorems.hex_7c.hex_a6.Thm_WeilConjectures_Etale_B7_exists_basicOpen_ext_eq_zero
import Theorems.hex_90.hex_8d.Thm_WeilConjectures_Etale_B7_ext_basicOpen_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.ext_top_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {R K S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K] [CommRing S]

local notation "𝕏" => Torsor.SpecR S

variable (K) in
include K in

/-- Vanishing of higher cohomology with finite constant coefficients on a quotient of a nice domain -/
theorem _root_.solution (π : R →+* S) (hπ : Function.Surjective π) (hR : IsAIC R)
    (M : Ab.{u + 1}) [Finite M] (q : ℕ)
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (topEtale 𝕏)) (const 𝕏 M) (q + 1)) :
    ξ = 0 := by
  have hS : IsAIC S := hR.of_surjective π hπ
  have hvan := ext_basicOpen_eq_zero (const 𝕏 M)
    (fun q O ξ P hP ↦ exists_basicOpen_ext_eq_zero hS ξ P hP)
    (ext_one_basicOpen_eq_zero K π hπ M) q (bO S 1) ⟨1, rfl⟩
  have htop : (⊤ : (𝕏).Opens) ≤ bO S 1 := by
    rw [bO, PrimeSpectrum.basicOpen_one]
  let b : topEtale 𝕏 ⟶ oE (bO S 1) :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift (bO S 1).ι (𝟙 _) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨x, htop trivial⟩, rfl⟩)) (IsOpenImmersion.lift_fac _ _ _) trivial
  have hid : b ≫ Torsor.toTop (oE (bO S 1)) = 𝟙 _ := Torsor.toTop_unique _ _
  have e : ξ = (Ext.mk₀ ((freeSheafFunctor _).map b)).comp
      ((Ext.mk₀ ((freeSheafFunctor _).map (Torsor.toTop (oE (bO S 1))))).comp ξ
        (zero_add _)) (zero_add _) := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      ← (freeSheafFunctor _).map_comp, hid, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
  rw [e, hvan ((Ext.mk₀ ((freeSheafFunctor _).map (Torsor.toTop (oE (bO S 1))))).comp ξ
    (zero_add _)), Ext.comp_zero]

end WeilConjectures.Etale.B7
end

end
