-- Prove2me | solution 1 for WeilConjectures.GaloisCohomology.isZero_H2_units_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:10.938742+00:00
-- url     : https://prove2.me/submissions/cbd69eac-f54b-471b-ab83-fb4af2b2c0b5

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.GaloisCohomology.isZero_H2_units_of_norm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory Limits Additive Rep

namespace WeilConjectures.GaloisCohomology

variable {F E : Type} [Field F] [Field E] [Algebra F E]

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] IsCyclic.commGroup in

/-- For a cyclic extension with surjective norm, H^2 of the units vanishes -/
theorem _root_.solution [FiniteDimensional F E] [IsGalois F E] [IsCyclic Gal(E/F)]
    (hN : ∀ a : F, a ≠ 0 → ∃ b : E, Algebra.norm F b = a) :
    IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(E/F))
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2, y = 0 from
    ⟨fun y y' ↦ by rw [h y, h y']⟩
  intro y
  have hsurj := (ModuleCat.epi_iff_surjective
    (FiniteCyclicGroup.groupCohomologyπEven (Rep.ofAlgebraAutOnUnits F E) g hg 2 even_two)).1
    inferInstance
  obtain ⟨x, rfl⟩ := hsurj y
  rw [FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
  let u : Eˣ := toMul (toAdditive x.1)
  have hu : g u = u := by
    have h := LinearMap.mem_ker.1 x.2
    have h' : (Rep.ofAlgebraAutOnUnits F E).ρ g x.1 = x.1 := by
      rw [← sub_eq_zero]
      have := h
      simp only [sub_hom, Representation.IntertwiningMap.sub_toLinearMap, LinearMap.sub_apply] at this
      exact this
    have := congrArg (fun z ↦ ((toMul z : Eˣ) : E)) h'
    simpa [u] using this
  have hfix : ∀ σ : Gal(E/F), σ (u : E) = u := fun σ ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg σ)
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hu, ih]
    | pred m ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      conv_rhs => rw [← ih]
      congr 1
      rw [← hu, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hu]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : E)).2 hfix
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using ha.symm)
  obtain ⟨b, hb⟩ := hN a ha0
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hb
    exact ha0 hb.symm
  let bu : Eˣ := Units.mk0 b hb0
  refine ⟨toAdditive.symm (ofMul bu), ?_⟩
  apply toAdditive.injective
  apply Additive.toMul.injective
  apply Units.ext
  simp [Representation.norm, bu]
  rw [← Algebra.norm_eq_prod_automorphisms, hb, ha]
  rfl

end WeilConjectures.GaloisCohomology
end

end
