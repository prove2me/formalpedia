-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_finite_cover_ext_shriekGen_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:22.668948+00:00
-- url     : https://prove2.me/submissions/4027eccc-b25d-482a-a310-a2a37e119031

import Mathlib
import Definitions.hex_f5.hex_07.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy2
import Theorems.hex_05.hex_3f.Thm_WeilConjectures_PoincareDuality_exists_covering_genSheaf_ext_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_finite_cover_ext_shriekGen_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

theorem isConstructibleTorsion_shriekGen_of_isAffine {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsAffine V] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) :=
  (isConstructibleTorsion_iso (shriekGenIso ℓ j ν)).2
    (isConstructibleTorsion_shriek_of_isAffine j (isFiniteLocallyConstant_constant V _))

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

lemma mk₀_shriekGenMap_comp_eq_zero_iff (W : Scheme.{0}) (h : W ⟶ V) [Etale h] {s : ℕ}
    (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s) :
    (Ext.mk₀ (shriekGenMap ℓ j h ν)).comp y (zero_add s) = 0 ↔
      (Ext.mk₀ (genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h))).comp
        ((Ext.mk₀ (shriekGenIso ℓ j ν).inv).comp y (zero_add s)) (zero_add s) = 0 := by
  rw [shriekGenMap_eq, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  exact (extPrecompIso (shriekGenIso ℓ (h ≫ j) ν) _ s).map_eq_zero_iff

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

lemma etale_hom_left {X : Scheme.{0}} {A B : X.Etale} (f : A ⟶ B) : Etale f.left :=
  MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) f.left B.hom B.prop
    (by rw [MorphismProperty.Over.w f]; exact A.prop)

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

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

/-- Ext classes from a generator sheaf die on a finite cover -/
theorem _root_.solution {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [CompactSpace V] [IsLocallyNoetherian U]
    (ν : ℕ) (hG : IsConstructibleTorsion (shriekGen ℓ j ν)) (s : ℕ) (hs : 0 < s)
    (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s) :
    ∃ (n : ℕ) (Wk : Fin n → Scheme.{0}) (hk : ∀ k, Wk k ⟶ V) (_ : ∀ k, Etale (hk k)),
      ⋃ k, Set.range (hk k) = Set.univ ∧
      (∀ k, IsConstructibleTorsion (shriekGen ℓ (hk k ≫ j) ν)) ∧
      ∀ k, (Ext.mk₀ (shriekGenMap ℓ j (hk k) ν)).comp y (zero_add s) = 0 := by
  classical
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hN : ℓ ^ (ν + 1) ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero

  obtain ⟨R, hR, hRx⟩ := exists_covering_genSheaf_ext_eq_zero (T := shriekGenObj j) (ℓ ^ (ν + 1))
    hN (qSh ℓ U) (epi_nsmul_qSh ℓ U hN) s'
    ((Ext.mk₀ (shriekGenIso ℓ j ν).inv).comp y (zero_add (s' + 1)) :
      Ext (TorsionColim.genSheaf (shriekGenObj j) (ℓ ^ (ν + 1))) (qSh ℓ U) (s' + 1))

  haveI : CompactSpace (shriekGenObj j).left := ‹CompactSpace V›
  obtain ⟨ι, hι, W, f, hWa, hfR, hsurj⟩ := FilteredColim.exists_affine_refinement hR
  haveI := hι
  let e := Finite.equivFin ι

  let hk : ∀ k, (W (e.symm k)).left ⟶ V := fun k ↦ (f (e.symm k)).left
  have hke : ∀ k, Etale (hk k) := fun k ↦ etale_hom_left (f (e.symm k))
  refine ⟨Nat.card ι, fun k ↦ (W (e.symm k)).left, hk, hke, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨α, hα⟩ := hsurj x
    refine Set.mem_iUnion.2 ⟨e α, ?_⟩
    show x ∈ Set.range (f (e.symm (e α))).left
    rw [Equiv.symm_apply_apply]
    exact hα
  · have := hWa (e.symm k)
    have := hke k
    exact isConstructibleTorsion_shriekGen_of_isAffine ℓ (hk k ≫ j) ν
  · have := hke k
    refine (mk₀_shriekGenMap_comp_eq_zero_iff ℓ j ν _ (hk k) y).2 (hRx _ ?_)
    have hw : 𝟙 (W (e.symm k)).left ≫ (W (e.symm k)).hom = hk k ≫ j := by
      rw [Category.id_comp]; exact (MorphismProperty.Over.w (f (e.symm k))).symm
    have hm : shriekGenObjHom j (hk k) =
        (MorphismProperty.Over.homMk (𝟙 (W (e.symm k)).left) hw trivial :
          shriekGenObj (hk k ≫ j) ⟶ W (e.symm k)) ≫ f (e.symm k) :=
      MorphismProperty.Over.Hom.ext (by
        show (f (e.symm k)).left = 𝟙 (W (e.symm k)).left ≫ (f (e.symm k)).left
        rw [Category.id_comp])
    rw [hm]
    exact R.downward_closed (hfR _) _

end WeilConjectures.PoincareDuality
end

end
