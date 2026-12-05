-- Prove2me | solution 1 for WeilConjectures.Etale.pairHenselization_equiv_of_le_radical_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:22.634098+00:00
-- url     : https://prove2.me/submissions/96a7bf38-5e7f-4d80-a19a-14cadae5d695

import Mathlib
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Theorems.hex_0b.hex_b5.Thm_WeilConjectures_Etale_Henselization_eq_liftOut
import Theorems.hex_3a.hex_c7.Thm_WeilConjectures_Etale_henselianRing_radical

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pairHenselization_equiv_of_le_radical_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

/-- Henselizations along ideals with the same radical agree over the base -/
theorem _root_.solution {R : Type} [CommRing R] (I₁ I₂ : Ideal R)
    (h₁₂ : I₁ ≤ I₂) (h₂₁ : I₂ ≤ I₁.radical) :
    ∃ e : WeilConjectures.Etale.Henselization.pairHenselization I₁ ≃+*
      WeilConjectures.Etale.Henselization.pairHenselization I₂,
      ∀ r : R, e (algebraMap R _ r) = algebraMap R _ r := by
  let H₁ := WeilConjectures.Etale.Henselization.pairHenselization I₁
  let H₂ := WeilConjectures.Etale.Henselization.pairHenselization I₂
  have hrad : HenselianRing H₁ (I₁.map (algebraMap R H₁)).radical := henselianRing_radical _
  have hΦ : I₁.map (algebraMap R H₂) ≤ I₂.map (algebraMap R H₂) := Ideal.map_mono h₁₂
  have hΨ : I₂.map (algebraMap R H₁) ≤ (I₁.map (algebraMap R H₁)).radical :=
    (Ideal.map_mono h₂₁).trans (Ideal.map_radical_le _)
  have h₂₂ : I₂.map (algebraMap R H₂) ≤ I₂.map (algebraMap R H₂) := le_rfl
  have h₁₁ : I₁.map (algebraMap R H₁) ≤ (I₁.map (algebraMap R H₁)).radical := Ideal.le_radical
  let Φ : H₁ →+* H₂ := WeilConjectures.Etale.Henselization.liftOut I₁ _ hΦ
  let Ψ : H₂ →+* H₁ := WeilConjectures.Etale.Henselization.liftOut I₂ _ hΨ
  have hΦr : ∀ r : R, Φ (algebraMap R H₁ r) = algebraMap R H₂ r :=
    WeilConjectures.Etale.Henselization.liftOut_algebraMap I₁ _ hΦ
  have hΨr : ∀ r : R, Ψ (algebraMap R H₂ r) = algebraMap R H₁ r :=
    WeilConjectures.Etale.Henselization.liftOut_algebraMap I₂ _ hΨ
  have e₂ : Φ.comp Ψ = RingHom.id H₂ :=
    (WeilConjectures.Etale.Henselization.eq_liftOut I₂ _ h₂₂ (Φ.comp Ψ)
      fun r ↦ by rw [RingHom.comp_apply, hΨr, hΦr]).trans
    (WeilConjectures.Etale.Henselization.eq_liftOut I₂ _ h₂₂ (RingHom.id H₂)
      fun _ ↦ rfl).symm
  have e₁ : Ψ.comp Φ = RingHom.id H₁ :=
    (WeilConjectures.Etale.Henselization.eq_liftOut I₁ _ h₁₁ (Ψ.comp Φ)
      fun r ↦ by rw [RingHom.comp_apply, hΦr, hΨr]).trans
    (WeilConjectures.Etale.Henselization.eq_liftOut I₁ _ h₁₁ (RingHom.id H₁)
      fun _ ↦ rfl).symm
  exact ⟨RingEquiv.ofRingHom Φ Ψ e₂ e₁, hΦr⟩

end WeilConjectures.Etale
end

end
