-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.rho_surjective_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:09.265484+00:00
-- url     : https://prove2.me/submissions/34ada264-0803-4d38-b492-bb79cacd2b88

import Mathlib
import Definitions.hex_8c.hex_d5.Def_WeilConjectures_TraceFormula_ProjOShLimit
import Theorems.hex_f5.hex_2e.Thm_WeilConjectures_Etale_ProLim_exists_standardEtale_nbhd
import Theorems.hex_17.hex_54.Thm_Algebra_IsStandardEtale_exists_isStandardEtale_tensorProduct_algEquiv_of_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.rho_surjective_of_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {R R₀ : CommRingCat.{0}} (φ : R ⟶ R₀) (hφ : Function.Surjective φ.hom)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Spec R₀)

include hφ in

/-- Strict henselizations under a closed immersion of spectra -/
theorem _root_.solution : Function.Surjective (rho (Spec.map φ) z) := by
  intro x
  obtain ⟨R', g, hg, ψ, h, r, rfl⟩ := exists_ιR z x
  set γ := Spec.preimage g with hγdef
  have hγg : Spec.map γ = g := Spec.map_preimage g
  have hγ : γ.hom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (by rw [hγg]; exact hg)
  have hq : (RingHom.ker ψ.hom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, β, hβ, 𝔭, h𝔭, h𝔭q⟩ := exists_standardEtale_nbhd γ.hom hγ (RingHom.ker ψ.hom)
  let βc : R' ⟶ CommRingCat.of P.Ring := CommRingCat.ofHom β
  have hγβ : γ ≫ βc = CommRingCat.ofHom (algebraMap R₀ P.Ring) := by
    ext1; exact hβ
  have hβe : Etale (Spec.map βc) := by
    have : Etale (Spec.map βc ≫ g) := by
      rw [← hγg, ← Spec.map_comp, hγβ]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ g hg this

  have hpt : Spec.map βc (⟨𝔭, h𝔭⟩ : Spec (.of P.Ring)) = Spec.map ψ default := by
    rw [Spec.map_apply, Spec.map_apply]
    apply PrimeSpectrum.ext
    simp only [PrimeSpectrum.comap_asIdeal]
    rw [show (CommRingCat.Hom.hom βc) = β from rfl, h𝔭q, RingHom.ker_eq_comap_bot]
    congr 1
  obtain ⟨lP, hlP, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Spec.map βc) (Spec.map ψ) _ hpt
  set ψ' := Spec.preimage lP
  have hψ' : Spec.map ψ' = lP := Spec.map_preimage lP
  have hτ : βc ≫ ψ' = ψ := Spec.map_inj.1 (by rw [Spec.map_comp, hψ', hlP])
  obtain ⟨h', hx⟩ := ιR_etaleExt z R' (.of P.Ring) g ψ h βc ψ' hτ
  rw [← hx, CommRingCat.comp_apply]

  let _ : Algebra R R₀ := φ.hom.toAlgebra
  obtain ⟨S, _, _, hS, ⟨e⟩⟩ :=
    Algebra.IsStandardEtale.exists_isStandardEtale_tensorProduct_algEquiv_of_surjective
      (C := R) (C₀ := R₀) hφ P.Ring
  let μ : S →+* P.Ring := e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R)
    (A := R₀) (B := S)).toRingHom
  have hμs : Function.Surjective μ :=
    e.surjective.comp (Algebra.TensorProduct.includeRight_surjective (R := R) (S := R₀) S hφ)
  have hμ : μ.comp (algebraMap R S) = (algebraMap R₀ P.Ring).comp φ.hom := by
    ext a
    change e (Algebra.TensorProduct.includeRight (algebraMap R S a)) = algebraMap R₀ P.Ring (φ a)
    rw [Algebra.TensorProduct.includeRight.commutes, ← e.commutes]
    congr 1
  let gS : Spec (.of S) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : Etale gS := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let ψS : CommRingCat.of S ⟶ .of Ω := CommRingCat.ofHom μ ≫ ψ'
  have hzP : Spec.map ψ' ≫ Spec.map βc ≫ g = z := h'
  have hV : Spec.map ψS ≫ gS = z ≫ Spec.map φ := by
    have e1 : CommRingCat.ofHom (algebraMap R S) ≫ ψS =
        φ ≫ CommRingCat.ofHom (algebraMap R₀ P.Ring) ≫ ψ' := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      ext1
      exact hμ
    rw [← Spec.map_comp, e1, Spec.map_comp, Spec.map_comp, ← hγβ, Spec.map_comp, hγg]
    simp only [Category.assoc]
    rw [reassoc_of% hzP]
  let V := specNbhd (z ≫ Spec.map φ) (.of S) gS ψS hV

  have hL : Spec.map (CommRingCat.ofHom μ) ≫ gS = (Spec.map βc ≫ g) ≫ Spec.map φ := by
    rw [← Spec.map_comp, ← hγg, ← Spec.map_comp, ← Spec.map_comp, hγβ]
    congr 1
    ext1
    exact hμ
  let L : Spec (.of P.Ring) ⟶ pullback gS (Spec.map φ) := pullback.lift _ _ hL
  let NP := specNbhd z (.of P.Ring) (Spec.map βc ≫ g) ψ' h'
  let b : NP ⟶ (bcN (Spec.map φ) z).obj V :=
    mkNHom (MorphismProperty.Over.homMk L (pullback.lift_snd _ _ _) trivial) (by
      change Spec.map ψ' ≫ L = ((bcN (Spec.map φ) z).obj V).2.left
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        refine Eq.trans ?_ (bcNpt_fst (Spec.map φ) z V).symm
        rw [← Spec.map_comp]
        rfl
      · rw [Category.assoc, pullback.lift_snd]
        exact hzP.trans (bcNpt_snd (Spec.map φ) z V).symm)
  obtain ⟨s, hs⟩ := hμs (β r)
  refine ⟨ιR (z ≫ Spec.map φ) (.of S) gS ψS hV s, ?_⟩
  have h1 := ConcreteCategory.congr_hom (ι_rho (Spec.map φ) z V) ((Scheme.ΓSpecIso _).inv s)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [ιR, CommRingCat.comp_apply]
  erw [h1]
  refine (germ_eq b _).symm.trans ?_
  rw [ιR, CommRingCat.comp_apply]
  congr 1
  change (L ≫ pullback.fst gS (Spec.map φ)).appTop ((Scheme.ΓSpecIso _).inv s) = _
  rw [pullback.lift_fst, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  exact congrArg _ hs

end WeilConjectures.TraceFormula.Proj
end

end
