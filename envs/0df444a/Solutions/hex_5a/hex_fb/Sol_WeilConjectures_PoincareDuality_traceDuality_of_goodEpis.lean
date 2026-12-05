-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.traceDuality_of_goodEpis
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:45.956148+00:00
-- url     : https://prove2.me/submissions/b50c69cc-8a6c-4f44-8bf9-ea3982e8bd9a

import Mathlib
import Theorems.hex_b3.hex_4d.Thm_WeilConjectures_PoincareDuality_bijective_dualMap_zero_of_goodEpis
import Theorems.hex_aa.hex_20.Thm_WeilConjectures_PoincareDuality_dualMap_eq_zero_of_kill
import Theorems.hex_3b.hex_95.Thm_WeilConjectures_PoincareDuality_exists_factor_qlzl

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.traceDuality_of_goodEpis`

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

end Hc

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma traceDuality_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    TraceDuality ℓ i d Tr F ↔
      ∀ r s (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := Iff.rfl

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

set_option maxHeartbeats 400000 in

/-- Trace duality by resolution -/
theorem _root_.solution (P : SmallEtaleAbelianSheaf (openCompl i).toScheme → Prop)
    (hres : ∀ F, P F → ∃ (M : SmallEtaleAbelianSheaf (openCompl i).toScheme) (p : M ⟶ F),
      Epi p ∧ TraceDuality ℓ i d Tr M ∧ P (kernel p))
    (hvan : ∀ F, P F →
      Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) (2 * d + 1))) :
    ∀ F, P F → TraceDuality ℓ i d Tr F := by
  have key : ∀ s, ∀ F, P F → ∀ r (h : r + s = 2 * d),
      Function.Bijective (dualMap ℓ i d Tr F r s h) := by
    intro s
    induction s with
    | zero =>
      exact bijective_dualMap_zero_of_goodEpis ℓ i d Tr P (fun F hF => by
        obtain ⟨M, p, hp, hM, hK⟩ := hres F hF
        exact ⟨M, p, hp, fun r h => (traceDuality_iff ℓ i d Tr M).1 hM r 0 h, hK⟩) hvan
    | succ s ih =>

      have injS : ∀ F, P F → ∀ r (h : r + (s + 1) = 2 * d),
          Function.Injective (dualMap ℓ i d Tr F r (s + 1) h) := by
        intro F hF r h
        have h₁ : (r + 1) + s = 2 * d := by omega
        rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨M, p, hp, hM, hK⟩ := hres F hF
        have hbM := (traceDuality_iff ℓ i d Tr M).1 hM
        have hpy : (Ext.mk₀ p).comp y (zero_add (s + 1)) = 0 := by
          apply (hbM r (s + 1) h).1
          rw [map_zero, dualMap_natural, hy, AddMonoidHom.zero_comp]
        exact dualMap_eq_zero_of_kill ℓ i d Tr p hp r s h h₁ y hy hpy (hbM (r + 1) s h₁).2
          (ih _ hK (r + 1) h₁).1
      intro F hF r h
      have h₁ : (r + 1) + s = 2 * d := by omega
      refine ⟨injS F hF r h, ?_⟩

      intro β
      obtain ⟨M, p, hp, hM, hK⟩ := hres F hF
      have hbM := (traceDuality_iff ℓ i d Tr M).1 hM
      have hS := shortExact_kernel p hp
      obtain ⟨x, hx⟩ := (hbM r (s + 1) h).2 (β.comp (hcMap i p r))
      have e : (hcMap i p r).comp (hcMap i (kernel.ι p) r) = 0 := by
        rw [← hcMap_comp, kernel.condition, hcMap_zero]
      have hxι : (Ext.mk₀ (kernel.ι p)).comp x (zero_add (s + 1)) = 0 := by
        apply injS (kernel p) hK r h
        rw [map_zero, dualMap_natural, hx, AddMonoidHom.comp_assoc, e, AddMonoidHom.comp_zero]
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hS _ x hxι
      let β' := β - dualMap ℓ i d Tr F r (s + 1) h y
      have hpβ : β'.comp (hcMap i p r) = 0 := by
        have e2 : (dualMap ℓ i d Tr F r (s + 1) h y).comp (hcMap i p r) =
            β.comp (hcMap i p r) := by
          rw [← dualMap_natural]
          exact (congrArg _ hy).trans hx
        rw [AddMonoidHom.sub_comp, e2, sub_self]
      obtain ⟨γ, hγ⟩ := exists_factor_qlzl ℓ
        (Ext.postcomp ((shriek (jCompl i)).mapExtAddHom F (kernel p) 1 hS.extClass) _
          (rfl : r + 1 = r + 1)) β'
        (fun x hx => by
          obtain ⟨x₂, rfl⟩ := hc_exact_g i p hp r x hx
          exact congrArg (fun φ => φ x₂) hpβ)
      obtain ⟨z, hz⟩ := (ih _ hK (r + 1) h₁).2 γ
      refine ⟨y + hS.extClass.comp z (add_comm 1 s), AddMonoidHom.ext fun x' => ?_⟩
      rw [map_add, AddMonoidHom.add_apply]
      erw [dualMap_delta ℓ i d Tr hS r s h₁ h z x']
      change _ + dualMap ℓ i d Tr (kernel p) (r + 1) s h₁ z _ = _
      rw [hz]
      erw [hγ x']
      simp only [β', AddMonoidHom.sub_apply]
      abel
  intro F hF
  exact (traceDuality_iff ℓ i d Tr F).2 fun r s h => key s F hF r h

end Engine

end WeilConjectures.PoincareDuality
end

end
