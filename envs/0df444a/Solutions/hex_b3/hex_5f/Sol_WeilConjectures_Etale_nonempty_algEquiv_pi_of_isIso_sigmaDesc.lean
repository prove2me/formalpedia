-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_algEquiv_pi_of_isIso_sigmaDesc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:15.860885+00:00
-- url     : https://prove2.me/submissions/fce52fbf-da5a-4f8b-8f00-83913f77b324

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra
import Theorems.hex_4b.hex_d4.Thm_WeilConjectures_Etale_bijective_sigmaiota_appTop

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_algEquiv_pi_of_isIso_sigmaDesc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- Sections giving $\coprod^rU\cong W$ give $\Gamma(W)\cong S^r$ -/
theorem _root_.solution {S : Type} [CommRing S]
    (U : (Spec (.of S)).Opens) (hU : Function.Bijective U.ι.appTop)
    {Vh : Scheme.{0}} (π : Vh ⟶ U.toScheme) (r : ℕ) (σ : Fin r → (U.toScheme ⟶ Vh))
    (hσ : ∀ i, σ i ≫ π = 𝟙 _) (hiso : IsIso (Sigma.desc σ)) :
    letI : Algebra S Γ(Vh, ⊤) := (sectionRingMap (π ≫ U.ι)).toAlgebra
    Nonempty (Γ(Vh, ⊤) ≃ₐ[S] (Fin r → S)) := by
  letI : Algebra S Γ(Vh, ⊤) := (sectionRingMap (π ≫ U.ι)).toAlgebra
  let Ψ : Γ(Vh, ⊤) →+* (Fin r → Γ(U.toScheme, ⊤)) := Pi.ringHom fun i ↦ (σ i).appTop.hom
  have hΨ : Function.Bijective Ψ := by
    haveI : IsIso (Sigma.desc σ).appTop := inferInstanceAs (IsIso ((Sigma.desc σ).app ⊤))
    have h1 : Function.Bijective (Sigma.desc σ).appTop := ConcreteCategory.bijective_of_isIso _
    have h2 := WeilConjectures.Etale.bijective_sigmaiota_appTop (fun _ : Fin r ↦ U.toScheme)
    have he : ⇑Ψ = (fun b i ↦ (Sigma.ι (fun _ : Fin r ↦ U.toScheme) i).appTop b) ∘
        ⇑(Sigma.desc σ).appTop := by
      funext b i
      have hi : (σ i).appTop = (Sigma.desc σ).appTop ≫
          (Sigma.ι (fun _ : Fin r ↦ U.toScheme) i).appTop := by
        rw [← Scheme.Hom.comp_appTop, Sigma.ι_desc]
      change (σ i).appTop b = _
      rw [hi]
      rfl
    rw [he]
    exact h2.comp h1
  let ρ : S →+* Γ(U.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ U.ι.appTop).hom
  have hρ : Function.Bijective ρ := by
    have e : ⇑ρ = ⇑U.ι.appTop ∘ ⇑(Scheme.ΓSpecIso (.of S)).inv :=
      funext fun _ ↦ rfl
    rw [e]
    exact hU.comp (ConcreteCategory.bijective_of_isIso _)
  have hm : ∀ i, (Scheme.ΓSpecIso (.of S)).inv ≫ (π ≫ U.ι).appTop ≫ (σ i).appTop =
      (Scheme.ΓSpecIso (.of S)).inv ≫ U.ι.appTop := by
    intro i
    rw [← Scheme.Hom.comp_appTop, ← Category.assoc, hσ, Category.id_comp]
  have hcomm : ∀ i s, (σ i).appTop (sectionRingMap (π ≫ U.ι) s) = ρ s := by
    intro i s
    have := congrArg (fun φ ↦ φ s) (hm i)
    simpa only [CategoryTheory.comp_apply, sectionRingMap, ρ] using this
  let e : Γ(Vh, ⊤) ≃+* (Fin r → S) :=
    (RingEquiv.ofBijective Ψ hΨ).trans
      (RingEquiv.piCongrRight fun _ ↦ (RingEquiv.ofBijective ρ hρ).symm)
  refine ⟨AlgEquiv.ofRingEquiv (f := e) fun s ↦ ?_⟩
  funext i
  change (RingEquiv.ofBijective ρ hρ).symm ((σ i).appTop (sectionRingMap (π ≫ U.ι) s)) = s
  rw [hcomm]
  exact (RingEquiv.ofBijective ρ hρ).symm_apply_apply s

end WeilConjectures.Etale
end

end
