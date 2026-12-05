-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.bijective_dualMap_zero_of_goodEpis
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:16.355393+00:00
-- url     : https://prove2.me/submissions/4bb04932-e110-4353-968d-ac5fb5cc3a8c

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.bijective_dualMap_zero_of_goodEpis`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

lemma hcMap_zero (F G : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r : ℕ) :
    hcMap i (0 : F ⟶ G) r = 0 := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (0 : F ⟶ G))) (add_zero r) = 0
  rw [CategoryTheory.Functor.map_zero, Ext.mk₀_zero, Ext.comp_zero]

lemma hc_exact_g {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F) (hp : Epi p)
    (r : ℕ) (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r)
    (hx : x.comp ((shriek (jCompl i)).mapExtAddHom F (kernel p) 1
      (shortExact_kernel p hp).extClass) rfl = 0) :
    ∃ x₂, hcMap i p r x₂ = x := by
  have hS' := (shortExact_kernel p hp).map_of_exact (shriek (jCompl i))
  rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass] at hx
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS' x rfl hx
  exact ⟨x₂, hx₂⟩

lemma hcMap_surjective_of_epi {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F)
    (hp : Epi p) (r : ℕ)
    (hv : Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (kernel p)) (r + 1))) :
    Function.Surjective (hcMap i p r) := fun x =>
  hc_exact_g i p hp r x (@Subsingleton.elim _ hv _ _)

end Hc

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma dualMap_natural {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G)
    (r s : ℕ) (h : r + s = 2 * d) (y : Ext G (qSh ℓ (openCompl i).toScheme) s) :
    dualMap ℓ i d Tr F r s h ((Ext.mk₀ p).comp y (zero_add s)) =
      (dualMap ℓ i d Tr G r s h y).comp (hcMap i p r) := by
  ext x
  show Tr (x.comp (((Ext.mk₀ p).comp y (zero_add s)).mapExactFunctor (shriek (jCompl i))) h) =
    Tr ((x.comp (Ext.mk₀ ((shriek (jCompl i)).map p)) (add_zero r)).comp
      (y.mapExactFunctor (shriek (jCompl i))) h)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (add_zero r) (zero_add s) (by omega)]

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Engine

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

/-- Duality in degree zero by resolution -/
theorem _root_.solution
    (P : SmallEtaleAbelianSheaf (openCompl i).toScheme → Prop)
    (hres : ∀ F, P F → ∃ (M : SmallEtaleAbelianSheaf (openCompl i).toScheme) (p : M ⟶ F),
      Epi p ∧ (∀ r (h : r + 0 = 2 * d), Function.Bijective (dualMap ℓ i d Tr M r 0 h)) ∧
        P (kernel p))
    (hvan : ∀ F, P F →
      Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) (2 * d + 1))) :
    ∀ F, P F → ∀ r (h : r + 0 = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r 0 h) := by

  have inj0 : ∀ F, P F → ∀ r (h : r + 0 = 2 * d), Function.Injective (dualMap ℓ i d Tr F r 0 h) := by
    intro F hF r h
    obtain ⟨M, p, hp, hM, -⟩ := hres F hF
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : dualMap ℓ i d Tr M r 0 h ((Ext.mk₀ p).comp y (zero_add 0)) = 0 := by
      rw [dualMap_natural, hy, AddMonoidHom.zero_comp]
    have h2 : (Ext.mk₀ p).comp y (zero_add 0) = 0 := (hM r h).1 (h1.trans (map_zero _).symm)
    exact Ext.precomp_mk₀_injective_of_epi _ p
      (show ((Ext.mk₀ p).precomp _ (zero_add 0)) y = ((Ext.mk₀ p).precomp _ (zero_add 0)) 0 by
        rw [map_zero]; exact h2)
  intro F hF r h
  refine ⟨inj0 F hF r h, ?_⟩

  obtain rfl : r = 2 * d := by omega
  obtain ⟨M, p, hp, hM, hK⟩ := hres F hF
  have hS := shortExact_kernel p hp
  intro β
  obtain ⟨z, hz⟩ := (hM (2 * d) h).2 (β.comp (hcMap i p (2 * d)))
  have e : (hcMap i p (2 * d)).comp (hcMap i (kernel.ι p) (2 * d)) = 0 := by
    rw [← hcMap_comp, kernel.condition, hcMap_zero]
  have hzι : (Ext.mk₀ (kernel.ι p)).comp z (zero_add 0) = 0 := by
    apply inj0 (kernel p) hK (2 * d) h
    rw [map_zero, dualMap_natural, hz, AddMonoidHom.comp_assoc, e, AddMonoidHom.comp_zero]
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hS _ z hzι
  refine ⟨y, AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨x₂, rfl⟩ := hcMap_surjective_of_epi i p hp (2 * d) (hvan _ hK) x
  have e2 : (dualMap ℓ i d Tr F (2 * d) 0 h y).comp (hcMap i p (2 * d)) =
      β.comp (hcMap i p (2 * d)) := by
    rw [← dualMap_natural]
    exact (congrArg _ hy).trans hz
  exact congrArg (fun φ => φ x₂) e2

end Engine

end WeilConjectures.PoincareDuality
end

end
