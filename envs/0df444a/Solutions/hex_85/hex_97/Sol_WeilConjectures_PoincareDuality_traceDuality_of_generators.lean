-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.traceDuality_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:27.155511+00:00
-- url     : https://prove2.me/submissions/03140c72-8c43-4505-b855-beb207a3b198

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase
import Theorems.hex_3b.hex_95.Thm_WeilConjectures_PoincareDuality_exists_factor_qlzl
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.traceDuality_of_generators`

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

lemma nsmul_id_kernel_eq_zero {X : Scheme.{0}} {M F : SmallEtaleAbelianSheaf X} (p : M ⟶ F)
    (n : ℕ) (hM : n • 𝟙 M = 0) : n • 𝟙 (kernel p) = 0 := by
  have e : n • kernel.ι p = kernel.ι p ≫ (n • 𝟙 M) := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
  rw [← cancel_mono (kernel.ι p), Preadditive.nsmul_comp, Category.id_comp, zero_comp, e, hM,
    comp_zero]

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

lemma traceDuality_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    TraceDuality ℓ i d Tr F ↔
      ∀ r s (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := Iff.rfl

lemma degZero_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    DegZeroDuality ℓ i d Tr F ↔ Function.Bijective (dualMap ℓ i d Tr F (2 * d) 0 (add_zero _)) :=
  Iff.rfl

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

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

/-- Duality for constructible sheaves from duality on generators -/
theorem _root_.solution (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (h0 : ∀ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ),
      DegZeroDuality ℓ i d Tr (shriekGen ℓ j ν))
    (hgen : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
      ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
        (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧ Epi p)
    (hExt : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ s, 0 < s → ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) s,
      ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
        (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
          Epi p ∧ (Ext.mk₀ p).comp y (zero_add s) = 0)
    (hHc : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r, r < 2 * d →
      ∀ α : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+ QlZl ℓ,
      ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
        (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
          Epi p ∧ α.comp (hcMap i p r) = 0)
    (hvan : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r, 2 * d < r → Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r)) :
    ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → TraceDuality ℓ i d Tr F := by

  have inj0 : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r (h : r + 0 = 2 * d),
        Function.Injective (dualMap ℓ i d Tr F r 0 h) := by
    intro F hF hN r h
    obtain rfl : r = 2 * d := by omega
    obtain ⟨V, j, hj, ν, p, -, hp⟩ := hgen F hF hN
    have hb := (degZero_iff ℓ i d Tr _).1 (@h0 V j hj ν)
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : dualMap ℓ i d Tr _ (2 * d) 0 h ((Ext.mk₀ p).comp y (zero_add 0)) = 0 := by
      rw [dualMap_natural, hy, AddMonoidHom.zero_comp]
    have h2 : (Ext.mk₀ p).comp y (zero_add 0) = 0 := hb.1 (h1.trans (map_zero _).symm)
    have := hp
    exact Ext.precomp_mk₀_injective_of_epi _ p
      (show ((Ext.mk₀ p).precomp _ (zero_add 0)) y = ((Ext.mk₀ p).precomp _ (zero_add 0)) 0 by
        rw [map_zero]; exact h2)

  have surj0 : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r (h : r + 0 = 2 * d),
        Function.Surjective (dualMap ℓ i d Tr F r 0 h) := by
    intro F hF hN r h
    obtain rfl : r = 2 * d := by omega
    obtain ⟨V, j, hj, ν, p, hM, hp⟩ := hgen F hF hN
    have hS := shortExact_kernel p hp
    have hK : IsConstructibleTorsion (kernel p) := isConstructibleTorsion_kernel p hM hF
    have hKN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 (kernel p) = 0 :=
      ⟨ν + 1, nsmul_id_kernel_eq_zero p _ (@shriekGen_torsion ℓ _ _ _ j hj ν)⟩
    have hb := (degZero_iff ℓ i d Tr _).1 (@h0 V j hj ν)
    intro β
    obtain ⟨z, hz⟩ := hb.2 (β.comp (hcMap i p (2 * d)))
    have e : (hcMap i p (2 * d)).comp (hcMap i (kernel.ι p) (2 * d)) = 0 := by
      rw [← hcMap_comp, kernel.condition, hcMap_zero]
    have hzι : (Ext.mk₀ (kernel.ι p)).comp z (zero_add 0) = 0 := by
      apply inj0 (kernel p) hK hKN (2 * d) h
      rw [map_zero, dualMap_natural, hz, AddMonoidHom.comp_assoc, e, AddMonoidHom.comp_zero]
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hS _ z hzι
    refine ⟨y, AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨x₂, rfl⟩ := hcMap_surjective_of_epi i p hp (2 * d) (hvan _ hK hKN _ (by omega)) x
    have e2 : (dualMap ℓ i d Tr F (2 * d) 0 h y).comp (hcMap i p (2 * d)) =
        β.comp (hcMap i p (2 * d)) := by
      rw [← dualMap_natural]
      exact (congrArg _ hy).trans hz
    exact congrArg (fun φ => φ x₂) e2
  have key : ∀ s, ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r (h : r + s = 2 * d),
        Function.Bijective (dualMap ℓ i d Tr F r s h) := by
    intro s
    induction s with
    | zero => exact fun F hF hN r h => ⟨inj0 F hF hN r h, surj0 F hF hN r h⟩
    | succ s ih =>
      intro F hF hN r h
      have h₁ : (r + 1) + s = 2 * d := by omega
      refine ⟨?_, ?_⟩
      ·
        rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨V, j, hj, ν, p, hM, hp, hpy⟩ := hExt F hF hN (s + 1) (Nat.succ_pos s) y
        have hK : IsConstructibleTorsion (kernel p) := isConstructibleTorsion_kernel p hM hF
        have hKN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 (kernel p) = 0 :=
          ⟨ν + 1, nsmul_id_kernel_eq_zero p _ (@shriekGen_torsion ℓ _ _ _ j hj ν)⟩
        have hMN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 (shriekGen ℓ j ν) = 0 :=
          ⟨ν + 1, @shriekGen_torsion ℓ _ _ _ j hj ν⟩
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
        obtain ⟨w, hw⟩ := (ih _ hM hMN (r + 1) h₁).2 ψ
        have hzw : (Ext.mk₀ (kernel.ι p)).comp w (zero_add s) = z := by
          apply (ih _ hK hKN (r + 1) h₁).1
          rw [dualMap_natural, hw]
          exact AddMonoidHom.ext hψ
        rw [← hzw]
        exact hS.extClass_comp_assoc w
      ·
        intro β
        obtain ⟨V, j, hj, ν, p, hM, hp, hpβ⟩ := hHc F hF hN r (by omega) β
        have hK : IsConstructibleTorsion (kernel p) := isConstructibleTorsion_kernel p hM hF
        have hKN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 (kernel p) = 0 :=
          ⟨ν + 1, nsmul_id_kernel_eq_zero p _ (@shriekGen_torsion ℓ _ _ _ j hj ν)⟩
        have hS := shortExact_kernel p hp
        obtain ⟨γ, hγ⟩ := exists_factor_qlzl ℓ
          (Ext.postcomp ((shriek (jCompl i)).mapExtAddHom F (kernel p) 1 hS.extClass) _
            (rfl : r + 1 = r + 1)) β
          (fun x hx => by
            obtain ⟨x₂, rfl⟩ := hc_exact_g i p hp r x hx
            exact congrArg (fun φ => φ x₂) hpβ)
        obtain ⟨z, hz⟩ := (ih _ hK hKN (r + 1) h₁).2 γ
        refine ⟨hS.extClass.comp z (add_comm 1 s), AddMonoidHom.ext fun x => ?_⟩
        refine (dualMap_delta ℓ i d Tr hS r s h₁ h z x).trans ?_
        show dualMap ℓ i d Tr (kernel p) (r + 1) s h₁ z _ = β x
        rw [hz]
        exact hγ x
  intro F hF hN
  exact (traceDuality_iff ℓ i d Tr F).2 fun r s h => key s F hF hN r h

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

end Steps

end WeilConjectures.PoincareDuality
end

end
