-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.psiUnivHomeoHyp_of_isFiniteRadicialExt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:29:01.677211+00:00
-- url     : https://prove2.me/submissions/14932b0e-35dd-4727-a167-565a688827b2

import Mathlib
import Definitions.hex_56.hex_fd.Def_WeilConjectures_TraceFormula_FinitenessRadicialHensel
import Theorems.hex_8a.hex_7c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frobSandwich
import Theorems.hex_2d.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_isFrobPow_spec
import Theorems.hex_08.hex_7d.Thm_WeilConjectures_TraceFormula_Finiteness_psi_univHomeo_of_sandwich

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.psiUnivHomeoHyp_of_isFiniteRadicialExt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {N : ℕ}
  {X X' : Scheme.{0}}
  (g : X' ⟶ X)
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  [QuasiCompact f]
  [QuasiSeparated f]
  [QuasiCompact f']
  [QuasiSeparated f']

end Main

/-- Finite radicial extensions satisfy the henselization hypothesis -/
theorem _root_.solution {R B : Type} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    PsiUnivHomeoHyp (specExt R B) := by
  unfold PsiUnivHomeoHyp
  intro Ω _ _ s'
  have hR : ExpChar R (ringExpChar R) := ringExpChar.of_eq rfl
  rcases expChar_is_prime_or_one R (ringExpChar R) with hp | h1
  · obtain ⟨N, φ, hφ1, hφ2⟩ := exists_frobSandwich hE
    generalize hq : ringExpChar R = q at hp hφ1 hφ2 hE
    have : Fact q.Prime := ⟨hp⟩
    have : CharP R q := by
      rcases (ringExpChar.of_eq hq : ExpChar R q) with _ | ⟨_⟩
      · exact absurd hp Nat.not_prime_one
      · infer_instance
    have : CharP B q := charP_of_injective_algebraMap hE.2.1 q
    let ψ : ZMod q →+* R := ZMod.castHom (dvd_refl q) R
    let fV : Spec (.of R) ⟶ Spec (.of (ZMod q)) := Spec.map (CommRingCat.ofHom ψ)
    have hfV' : specExt R B ≫ fV = Spec.map (CommRingCat.ofHom ((algebraMap R B).comp ψ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hV := isFrobPow_spec q N R ψ
    have hV' := isFrobPow_spec q N B ((algebraMap R B).comp ψ)
    rw [← hfV'] at hV'
    refine psi_univHomeo_of_sandwich (specExt R B) fV (Spec.map (CommRingCat.ofHom φ)) hV hV'
      ?_ ?_ s'
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      simp only [RingHom.coe_comp, Function.comp_apply, hφ1, iterateFrobenius_def]
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext y
      simp only [RingHom.coe_comp, Function.comp_apply, hφ2, iterateFrobenius_def]
  · have := isIso_spec_of_ringExpChar_eq_one hE h1
    have : IsIntegralHom (specExt R B) := isIntegralHom_spec hE
    have : UniversallyInjective (specExt R B) := universallyInjective_spec hE
    have : Surjective (specExt R B) := surjective_spec hE
    have : IsIso (psi (specExt R B) s') := by

      have : Etale (specExt R B) := MorphismProperty.of_isIso @Etale _
      infer_instance
    exact ⟨inferInstance, inferInstance, inferInstance⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
