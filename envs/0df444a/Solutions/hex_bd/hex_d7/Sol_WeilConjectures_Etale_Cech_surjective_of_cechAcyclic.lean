-- Prove2me | solution 1 for WeilConjectures.Etale.Cech.surjective_of_cechAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:24:51.062923+00:00
-- url     : https://prove2.me/submissions/835bbc90-35ae-4785-932f-c445272f95d5

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Theorems.hex_56.hex_86.Thm_WeilConjectures_Etale_Cech_arrows_compatible_of_dC_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Cech.surjective_of_cechAcyclic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]

variable (J : GrothendieckTopology C)

variable {J}

section Cartan

variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

variable (D : CartanData J)

variable {D}

/-- Surjectivity onto the cokernel over the base objects -/
theorem _root_.solution {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) [Mono ι]
    (hF : CechAcyclicFor D F) {U : C} (hU : U ∈ D.𝔅) :
    Function.Surjective ((cokernel.π ι).hom.app (op U)) := by
  intro s
  set π := cokernel.π ι
  have hS := embSeq_shortExact ι
  have hls : Presheaf.IsLocallySurjective J π.hom :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u + 1} π).mpr inferInstance
  obtain ⟨𝒰, h𝒰, hsub⟩ := D.refines U hU _ (Presheaf.imageSieve_mem J π.hom s)
  choose t ht using hsub

  let t' : Cochain 𝒰 G.obj 0 := fun τ ↦ G.obj.map (proj 𝒰 τ 0).op (t (τ 0))
  have hπt' : mapCochain 𝒰 π.hom 0 t' = fun τ ↦ (cokernel ι).obj.map (base 𝒰 τ).op s := by
    funext τ
    rw [mapCochain_apply, ← ConcreteCategory.comp_apply, π.hom.naturality,
      ConcreteCategory.comp_apply, ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, WidePullback.π_arrow]

  have hc : ∀ σ, ∃ f, ι.hom.app _ f = dC 𝒰 G.obj 0 t' σ := fun σ ↦ by
    refine sections_exact hS _ ?_
    have := congr_fun (dC_mapCochain 𝒰 π.hom 0 t') σ
    rw [hπt', dC_res_zero] at this
    exact this.symm
  choose c' hc' using hc
  have hinj : Function.Injective (mapCochain 𝒰 ι.hom 2) := fun a b hab ↦
    funext fun σ ↦ sections_injective ι _ (congr_fun hab σ)
  have hdc' : dC 𝒰 F.obj 1 c' = 0 := by
    apply hinj
    rw [← dC_mapCochain, map_zero]
    have : mapCochain 𝒰 ι.hom 1 c' = dC 𝒰 G.obj 0 t' := funext hc'
    rw [this, dC_dC]
  obtain ⟨b, hb⟩ := hF U hU 𝒰 h𝒰 0 c' hdc'

  let t'' := t' - mapCochain 𝒰 ι.hom 0 b
  have hdt'' : dC 𝒰 G.obj 0 t'' = 0 := by
    rw [map_sub, dC_mapCochain, hb, sub_eq_zero]
    exact (funext hc').symm
  obtain ⟨g, hg⟩ := exists_glue G 𝒰 (D.covering U hU 𝒰 h𝒰) t'' hdt''
  refine ⟨g, eq_of_base (cokernel ι) 𝒰 (D.covering U hU 𝒰 h𝒰) _ _ fun τ ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← π.hom.naturality, ConcreteCategory.comp_apply, hg]
  have := congr_fun hπt' τ
  rw [mapCochain_apply] at this
  change π.hom.app _ (t' τ - ι.hom.app _ (b τ)) = _
  rw [map_sub, this, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  erw [← ObjectProperty.FullSubcategory.comp_hom, cokernel.condition]
  simp

end Cartan

end WeilConjectures.Etale.Cech
end

end
