-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.dualMap_eq_zero_of_kill
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:21.598218+00:00
-- url     : https://prove2.me/submissions/7852ea83-ecf3-48cc-97de-c6d4b8c2bd41

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase
import Theorems.hex_3b.hex_95.Thm_WeilConjectures_PoincareDuality_exists_factor_qlzl

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.dualMap_eq_zero_of_kill`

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

lemma hc_exact_f {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F) (hp : Epi p)
    (r : ℕ) (a : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (kernel p)) (r + 1))
    (ha : hcMap i (kernel.ι p) (r + 1) a = 0) :
    ∃ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r,
      x.comp ((shriek (jCompl i)).mapExtAddHom F (kernel p) 1
        (shortExact_kernel p hp).extClass) rfl = a := by
  have hS' := (shortExact_kernel p hp).map_of_exact (shriek (jCompl i))
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ hS' a ha rfl
  refine ⟨x, ?_⟩
  rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass]
  exact hx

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

lemma dualMap_delta {S : ShortComplex (SmallEtaleAbelianSheaf (openCompl i).toScheme)}
    (hS : S.ShortExact) (r s : ℕ) (h₁ : (r + 1) + s = 2 * d) (h₂ : r + (s + 1) = 2 * d)
    (y : Ext S.X₁ (qSh ℓ (openCompl i).toScheme) s)
    (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj S.X₃) r) :
    dualMap ℓ i d Tr S.X₃ r (s + 1) h₂ (hS.extClass.comp y (add_comm 1 s)) x =
      dualMap ℓ i d Tr S.X₁ (r + 1) s h₁ y
        (x.comp ((shriek (jCompl i)).mapExtAddHom S.X₃ S.X₁ 1 hS.extClass) rfl) := by
  show Tr (x.comp ((hS.extClass.comp y (add_comm 1 s)).mapExactFunctor (shriek (jCompl i))) h₂) =
    Tr ((x.comp (hS.extClass.mapExactFunctor (shriek (jCompl i))) rfl).comp
      (y.mapExactFunctor (shriek (jCompl i))) h₁)
  rw [Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ (rfl : r + 1 = r + 1) (add_comm 1 s) (by omega)]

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

/-- A class killed by an epimorphism is zero -/
theorem _root_.solution {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F)
    (hp : Epi p) (r s : ℕ) (h : r + (s + 1) = 2 * d) (h₁ : (r + 1) + s = 2 * d)
    (y : Ext F (qSh ℓ (openCompl i).toScheme) (s + 1)) (hy : dualMap ℓ i d Tr F r (s + 1) h y = 0)
    (hpy : (Ext.mk₀ p).comp y (zero_add (s + 1)) = 0)
    (hM : Function.Surjective (dualMap ℓ i d Tr M (r + 1) s h₁))
    (hK : Function.Injective (dualMap ℓ i d Tr (kernel p) (r + 1) s h₁)) : y = 0 := by
  have hS := shortExact_kernel p hp
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ y hpy (add_comm 1 s)
  have hφ : ∀ a, hcMap i (kernel.ι p) (r + 1) a = 0 →
      dualMap ℓ i d Tr (kernel p) (r + 1) s h₁ z a = 0 := by
    intro a ha
    obtain ⟨x, rfl⟩ := hc_exact_f i p hp r a ha
    have e := dualMap_delta ℓ i d Tr hS r s h₁ h z x
    rw [hy, AddMonoidHom.zero_apply] at e
    exact e.symm
  obtain ⟨ψ, hψ⟩ := exists_factor_qlzl ℓ (hcMap i (kernel.ι p) (r + 1)) _ hφ
  obtain ⟨w, hw⟩ := hM ψ
  have hzw : (Ext.mk₀ (kernel.ι p)).comp w (zero_add s) = z := by
    apply hK
    rw [dualMap_natural, hw]
    exact AddMonoidHom.ext hψ
  rw [← hzw]
  exact hS.extClass_comp_assoc w

end Engine

end WeilConjectures.PoincareDuality
end

end
