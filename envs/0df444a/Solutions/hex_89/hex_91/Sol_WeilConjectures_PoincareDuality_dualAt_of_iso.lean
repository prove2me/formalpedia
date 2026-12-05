-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.dualAt_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:20.601843+00:00
-- url     : https://prove2.me/submissions/e197e76b-c19d-48ad-9a20-7628cea9fae3

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.dualAt_of_iso`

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

section Dual

lemma hcMap_id {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r : ℕ) :
    hcMap i (𝟙 F) r = AddMonoidHom.id _ := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (𝟙 F))) (add_zero r) = x
  rw [CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]

/-- Duality is invariant under isomorphism -/
theorem _root_.solution {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (e : F ≅ G) (s : ℕ)
    (hG : ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr G r s h)) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := by
  intro r h
  have hb := hG r h
  have hA : Function.Bijective
      (fun y : Ext G (qSh ℓ (openCompl i).toScheme) s => (Ext.mk₀ e.hom).comp y (zero_add s)) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun y => (Ext.mk₀ e.inv).comp y (zero_add s), fun y => ?_, fun y => ?_⟩
    · show (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp y (zero_add s)) (zero_add s) = y
      rw [← Ext.comp_assoc (Ext.mk₀ e.inv) (Ext.mk₀ e.hom) y (zero_add 0) (zero_add s)
        (zero_add s), Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]
    · show (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp y (zero_add s)) (zero_add s) = y
      rw [← Ext.comp_assoc (Ext.mk₀ e.hom) (Ext.mk₀ e.inv) y (zero_add 0) (zero_add s)
        (zero_add s), Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.mk₀_id_comp]
  have hB : Function.Bijective
      (fun φ : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r →+ QlZl ℓ =>
        φ.comp (hcMap i e.hom r)) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun φ => φ.comp (hcMap i e.inv r), fun φ => ?_, fun φ => ?_⟩
    · show (φ.comp (hcMap i e.hom r)).comp (hcMap i e.inv r) = φ
      rw [AddMonoidHom.comp_assoc, ← hcMap_comp, e.inv_hom_id, hcMap_id, AddMonoidHom.comp_id]
    · show (φ.comp (hcMap i e.inv r)).comp (hcMap i e.hom r) = φ
      rw [AddMonoidHom.comp_assoc, ← hcMap_comp, e.hom_inv_id, hcMap_id, AddMonoidHom.comp_id]
  have key : ∀ y, dualMap ℓ i d Tr F r s h ((Ext.mk₀ e.hom).comp y (zero_add s)) =
      (dualMap ℓ i d Tr G r s h y).comp (hcMap i e.hom r) :=
    fun y => dualMap_natural ℓ i d Tr e.hom r s h y
  constructor
  · intro x x' hxx
    obtain ⟨y, rfl⟩ := hA.2 x
    obtain ⟨y', rfl⟩ := hA.2 x'
    dsimp only at hxx ⊢
    rw [key, key] at hxx
    rw [hb.1 (hB.1 hxx)]
  · intro β
    obtain ⟨β₀, rfl⟩ := hB.2 β
    obtain ⟨y, rfl⟩ := hb.2 β₀
    exact ⟨_, key y⟩

end Dual

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end Curve

end WeilConjectures.PoincareDuality
end

end
