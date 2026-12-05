-- Prove2me | solution 1 for WeilConjectures.Etale.Cech.cechAcyclic_iff_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:45:29.204197+00:00
-- url     : https://prove2.me/submissions/bfaa0e92-be67-4fa1-aac3-d2a73c4e1c83

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_8c.hex_56.Def_WeilConjectures_Etale_CechTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Cech.cechAcyclic_iff_of_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

set_option backward.isDefEq.respectTransparency.types false

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]
  {C' : Type u'} [Category.{v'} C'] [HasFiniteWidePullbacks C']

section Equiv

variable {U : C} (𝒰 : Family.{w} U) {U' : C'} {V' : 𝒰.ι → C'} {π' : ∀ i, V' i ⟶ U'}
  (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (F' : C'ᵒᵖ ⥤ AddCommGrpCat.{w})

variable {𝒰 F F'}
  (θ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι),
    ToType (F'.obj (op (nerve (fam' 𝒰 V' π') σ))) ≃+ ToType (F.obj (op (nerve 𝒰 σ))))
  (hθ : ∀ {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) x,
    θ σ (F'.map (nerveMap (fam' 𝒰 V' π') σ τ).op x) = F.map (nerveMap 𝒰 σ τ).op (θ (σ ∘ τ) x))

end Equiv

section Map

variable (G : C ⥤ C') [∀ n : ℕ, PreservesLimitsOfShape (WidePullbackShape (Fin (n + 1))) G]
  {U : C} (𝒰 : Family.{w} U)

variable (F : C'ᵒᵖ ⥤ AddCommGrpCat.{w})

end Map

section Bijective

variable {U : C} (𝒰 : Family.{w} U) {F F' : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ F')

/-- Čech acyclicity is invariant under a map of presheaves bijective on the nerve -/
theorem _root_.solution
    (hφ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι), Function.Bijective (φ.app (op (nerve 𝒰 σ)))) :
    CechAcyclic 𝒰 F ↔ CechAcyclic 𝒰 F' := by
  let θ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι),
      ToType (F.obj (op (nerve 𝒰 σ))) ≃+ ToType (F'.obj (op (nerve 𝒰 σ))) :=
    fun σ ↦ AddEquiv.ofBijective (φ.app _).hom (hφ σ)
  have hθ : ∀ {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) x,
      θ σ (F.map (nerveMap 𝒰 σ τ).op x) = F'.map (nerveMap 𝒰 σ τ).op (θ (σ ∘ τ) x) :=
    fun σ τ x ↦ NatTrans.naturality_apply φ _ x
  constructor
  · exact cechAcyclic_of_equiv (𝒰 := 𝒰) (V' := 𝒰.V) (π' := 𝒰.π) (fun σ ↦ θ σ) hθ
  · intro h
    refine cechAcyclic_of_equiv (𝒰 := 𝒰) (V' := 𝒰.V) (π' := 𝒰.π) (fun σ ↦ (θ σ).symm)
      (fun σ τ x ↦ ?_) h
    apply (θ σ).injective
    rw [AddEquiv.apply_symm_apply, hθ, AddEquiv.apply_symm_apply]

end Bijective

end WeilConjectures.Etale.Cech
end

end
