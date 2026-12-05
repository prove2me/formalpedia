-- Prove2me | solution 1 for WeilConjectures.P1Proper.TorsorClass.exists_real_affine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:22.792144+00:00
-- url     : https://prove2.me/submissions/cd439e87-a48e-4c14-97eb-21340b07ab8d

import Mathlib
import Definitions.hex_22.hex_15.Def_WeilConjectures_P1Proper_TorsorClassRealHeavy
import Theorems.hex_98.hex_8f.Thm_WeilConjectures_Etale_Torsor_exists_faithfullyFlat_lifts
import Theorems.hex_73.hex_c0.Thm_WeilConjectures_P1Proper_TorsorClass_exists_lifts_descAlg_prime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.TorsorClass.exists_real_affine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale TensorProduct

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe u

section Tors

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
  {S : Type u} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)

variable [Module.Flat R S] [Algebra.Etale R S]

variable {M : Ab.{u + 1}}

end Tors

section Taut

variable {R : Type u}
  [CommRing R]
  {ι : Type u}
  [AddCommGroup ι]
  [Fintype ι]
  [DecidableEq ι]
  {Z : Scheme.{u}}
  {θ : Z ≅ SpecR R}
  {S : Type u}
  [CommRing S]
  [Algebra R S]
  [Algebra.Etale R S]
  [Module.FaithfullyFlat R S]
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

end Taut

section Affine

variable {Z : Scheme.{u}} {M : Ab.{u + 1}}

variable [Finite M] {R : Type u} [CommRing R]

/-- Every section of the quotient is realized over an affine scheme -/
theorem _root_.solution (θ : Z ≅ SpecR R) {S' : ShortComplex (SmallEtaleAbelianSheaf Z)} (hS' : S'.ShortExact)
    [Injective S'.X₂] (e' : S'.X₁ ≅ LCM Z M) (s' : ToType (S'.X₃.obj.obj (op (topEtale Z)))) :
    ∃ P : FEtTorsor Z M, Nonempty (Real S' e' s' (U := topEtale Z) P) := by
  classical
  let ι : Type u := Shrink.{u} M
  have : Fintype ι := Fintype.ofFinite ι
  let ψι : ι ≃+ M := Shrink.addEquiv.{u} (α := M)
  let ψc : coef ι ≅ M := (AddEquiv.ulift.trans ψι).toAddCommGrpIso
  let eSq : (Sq (X := Z) (coef ι)).X₁ ≅ LCM Z M := LCiso ψc
  have hSq := Sq_shortExact (X := Z) (coef ι)

  obtain ⟨s₁, hs₁⟩ := exists_section_extClass (smallEtaleSiteTopology Z) hSq
    ((cls hS' e' s').comp (Ext.mk₀ eSq.inv) (add_zero 1))
  have hcls : cls hS' e' s' = cls hSq eSq s₁ := by
    show _ = (delta _ hSq s₁).comp (Ext.mk₀ eSq.hom) (add_zero 1)
    rw [hs₁, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Ext.comp_mk₀_id]

  obtain ⟨S, _, _, _, _, x, hx⟩ := exists_faithfullyFlat_lifts θ (ι := ι) s₁
  obtain ⟨z, hz₁, hz₂⟩ := WeilConjectures.P1Proper.TorsorClass.exists_lifts_descAlg_prime hx
  let E := cocycleOf hx
  let P : FEtTorsor Z M := affTorsor θ E ψι

  let κ : Eobj (topEtale Z) P ⟶ obj θ (Cd hx) :=
    MorphismProperty.Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ Spec.map _ ≫ θ.inv = pC θ E ≫ 𝟙 Z
      rw [Category.id_comp, Category.comp_id]) trivial
  have R₁ : Real (Sq (X := Z) (coef ι)) eSq s₁ (U := topEtale Z) P :=
    { y := (Sq (coef ι)).X₂.obj.map κ.op z
      g_y := by
        rw [NatTrans.naturality_apply, hz₁, map_map_apply]
        congr 1
      act_y := fun m ↦ by
        have hk : actE (topEtale Z) P m ≫ κ = κ ≫ homOf θ (transl E (ψι.symm m)) :=
          MorphismProperty.Over.Hom.ext (by
            change actC E (ψι.symm m) ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map _
            simp only [Category.comp_id, Category.id_comp])
        rw [map_map_apply, hk, ← map_map_apply, act_z hx z hz₂, map_add]
        congr 1
        rw [← NatTrans.naturality_apply]
        rfl }
  exact ⟨P, R₁.transfer' hS' e' s' hcls⟩

end Affine

end WeilConjectures.P1Proper.TorsorClass
end

end
