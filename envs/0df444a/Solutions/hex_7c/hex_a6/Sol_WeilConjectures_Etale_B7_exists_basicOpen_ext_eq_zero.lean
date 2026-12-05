-- Prove2me | solution 1 for WeilConjectures.Etale.B7.exists_basicOpen_ext_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:36.882742+00:00
-- url     : https://prove2.me/submissions/c0bc68e3-2ed7-4599-8466-374e35e1b538

import Mathlib
import Definitions.hex_c0.hex_2e.Def_WeilConjectures_Etale_OpenEtaleObjects
import Theorems.hex_dd.hex_13.Thm_WeilConjectures_Etale_B7_IsAIC_exists_pairSection
import Theorems.hex_31.hex_a3.Thm_WeilConjectures_Etale_B7_exists_covering_ext_eq_zero
import Theorems.hex_f5.hex_2e.Thm_WeilConjectures_Etale_ProLim_exists_standardEtale_nbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.exists_basicOpen_ext_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Site

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  [EnoughInjectives (Sheaf J Ab.{u + 1})]

end Site

section Zariski

variable {S : Type u} [CommRing S]

local notation "𝕏" => Torsor.SpecR S

/-- Over an absolutely integrally closed ring, positive degree classes vanish on a basic open -/
theorem _root_.solution (hS : IsAIC S) {O : (𝕏).Opens} {q : ℕ}
    {G : FiniteFields.Etale.SmallEtaleAbelianSheaf 𝕏}
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE O)) G (q + 1)) (P : 𝕏) (hP : P ∈ O) :
    ∃ u : S, P ∈ PrimeSpectrum.basicOpen u ∧ ∃ hle : (PrimeSpectrum.basicOpen u : (𝕏).Opens) ≤ O,
      (Ext.mk₀ ((freeSheafFunctor _).map (oHom hle))).comp ξ (zero_add _) = 0 := by
  let θ : 𝕏 ≅ Torsor.SpecR S := Iso.refl _
  obtain ⟨R, hR, hRξ⟩ := exists_covering_ext_eq_zero (Scheme.smallEtaleTopology 𝕏) q G ξ
  obtain ⟨W, a, hW, haR, w, hw⟩ := FilteredColim.exists_affine_arrow hR ⟨P, hP⟩
  obtain ⟨Q, hQ⟩ := Torsor.exists_toW_eq θ W w

  have hQP : PrimeSpectrum.comap (algebraMap S (Torsor.Γa θ W)) Q = P := by
    have h1 : ((Torsor.toW θ W) ≫ a).left Q = ⟨P, hP⟩ := by
      rw [MorphismProperty.Comma.comp_left]
      change a.left ((Torsor.toW θ W).left Q) = _
      rw [hQ, hw]
    have hc : ((Torsor.toW θ W) ≫ a).left ≫ O.ι = (Torsor.obj θ (Torsor.Γa θ W)).hom :=
      MorphismProperty.Over.w _
    have h3 : (Torsor.obj θ (Torsor.Γa θ W)).hom Q = O.ι ⟨P, hP⟩ := by
      rw [← hc, Scheme.Hom.comp_apply]
      exact congrArg O.ι h1
    simp only [θ, Torsor.obj, Scheme.Etale.mk, MorphismProperty.Over.mk_hom, Iso.refl_inv,
      Category.comp_id] at h3
    exact h3
  obtain ⟨Pst, β, hβ, 𝔭, h𝔭, h𝔭Q⟩ := ProLim.exists_standardEtale_nbhd
    (algebraMap S (Torsor.Γa θ W)) (RingHom.etale_algebraMap.2 inferInstance) Q.asIdeal
  obtain ⟨u, hu, σ, hσ⟩ := hS.exists_pairSection Pst 𝔭
  have hPu : P ∈ PrimeSpectrum.basicOpen u := by
    rw [PrimeSpectrum.mem_basicOpen, ← hQP, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, ← h𝔭Q,
      Ideal.mem_comap, ← RingHom.comp_apply, hβ]
    exact hu
  have hcomm : ∀ r, (σ.comp β) (algebraMap S _ r) = algebraMap S (Localization.Away u) r :=
    fun r ↦ by rw [← RingHom.comp_apply, RingHom.comp_assoc, hβ, hσ]
  let φ : Torsor.Γa θ W →ₐ[S] Localization.Away u := ⟨σ.comp β, hcomm⟩
  let b : oE (PrimeSpectrum.basicOpen u : (𝕏).Opens) ⟶ W :=
    toAway u ≫ Torsor.homOf θ φ ≫ Torsor.toW θ W
  have hle := le_of_hom (b ≫ a)
  refine ⟨u, hPu, hle, ?_⟩
  rw [oE_hom_ext (oHom hle) (b ≫ a), Functor.map_comp, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, hRξ a haR, Ext.comp_zero]

end Zariski

end WeilConjectures.Etale.B7
end

end
