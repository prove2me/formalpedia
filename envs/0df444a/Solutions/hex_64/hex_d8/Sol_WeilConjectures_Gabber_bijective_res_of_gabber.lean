-- Prove2me | solution 1 for WeilConjectures.Gabber.bijective_res_of_gabber
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:43:01.726354+00:00
-- url     : https://prove2.me/submissions/946aaf45-1ef0-4baa-8ac2-017cfa7bfa70

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Definitions.hex_c4.hex_ad.Def_WeilConjectures_Etale_GabberInduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Gabber.bijective_res_of_gabber`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Gabber

universe w w' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

variable (T : 𝒜 → Prop)

/-- Dévissage criterion for bijectivity of maps of Ext groups -/
theorem _root_.solution
    (hQ : ∀ {F F' : 𝒜} (m : F ⟶ F'), Mono m → T F → T F' → T (cokernel m))
    (h0 : ∀ F, T F → Function.Bijective (res R τ F 0))
    (hX : ∀ (q : ℕ) (F : 𝒜), T F → ∀ ξ : Ext O F (q + 1),
      ∃ (F' : 𝒜) (m : F ⟶ F'), Mono m ∧ T F' ∧ ξ.comp (Ext.mk₀ m) (add_zero _) = 0)
    (hZ : ∀ (q : ℕ) (F : 𝒜), T F → ∀ ξ : Ext O' (R.obj F) (q + 1),
      ∃ (F' : 𝒜) (m : F ⟶ F'), Mono m ∧ T F' ∧ ξ.comp (Ext.mk₀ (R.map m)) (add_zero _) = 0)
    (q : ℕ) (F : 𝒜) (hF : T F) : Function.Bijective (res R τ F q) := by
  induction q generalizing F with
  | zero => exact h0 F hF
  | succ q ih =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro ξ hξ
      obtain ⟨F', m, hm, hF', hξm⟩ := hX q F hF ξ
      let S := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel m }
      have hQS : T S.X₃ := hQ m hm hF hF'
      obtain ⟨η, rfl⟩ := Ext.covariant_sequence_exact₁ O hS ξ hξm rfl
      rw [show res R τ F (q + 1) (η.comp hS.extClass rfl) = _ from
        res_comp_extClass R τ hS q η] at hξ
      obtain ⟨θ, hθ⟩ := Ext.covariant_sequence_exact₃ O' (hS.map_of_exact R) _ rfl hξ
      obtain ⟨θ', rfl⟩ := (ih F' hF').2 θ
      have e : res R τ S.X₃ q (θ'.comp (Ext.mk₀ S.g) (add_zero q)) = res R τ S.X₃ q η := by
        rw [res_comp_mk₀]
        exact hθ
      rw [← (ih S.X₃ hQS).1 e, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
    · intro ξ
      obtain ⟨F', m, hm, hF', hξm⟩ := hZ q F hF ξ
      let S := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel m }
      have hQS : T S.X₃ := hQ m hm hF hF'
      obtain ⟨η, rfl⟩ := Ext.covariant_sequence_exact₁ O' (hS.map_of_exact R) ξ hξm rfl
      obtain ⟨η', rfl⟩ := (ih S.X₃ hQS).2 η
      exact ⟨η'.comp hS.extClass rfl, res_comp_extClass R τ hS q η'⟩

end WeilConjectures.Gabber
end

end
