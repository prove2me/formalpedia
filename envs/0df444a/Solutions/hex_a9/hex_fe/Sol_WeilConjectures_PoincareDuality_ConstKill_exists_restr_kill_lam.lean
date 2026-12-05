-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.ConstKill.exists_restr_kill_lam
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:18.432741+00:00
-- url     : https://prove2.me/submissions/3b540331-f9a1-43d6-9658-d8f3c841c24e

import Mathlib
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush
import Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.ConstKill.exists_restr_kill_lam`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.P1Proper.TorsorClass WeilConjectures.Etale WeilConjectures.PoincareDuality
open CategoryTheory.Abelian FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem exists_finiteEtale_res1_eq_zero {X : Scheme.{u}} (M : Ab.{u + 1}) [Finite M]
    (ξ : H1 X M) : ∃ (E : Scheme.{u}) (π : E ⟶ X), IsFinite π ∧ AlgebraicGeometry.Etale π ∧
      Surjective π ∧ res1 π M ξ = 0 := by
  have hT := torsorClass_cl M
  obtain ⟨P, hP⟩ := hT.surj X ξ
  have hQ := hT.pullback _ _ P.p P (P.pullback P.p) _ (P.isPullback_pullback _)
    (P.act_pullback_fst _)
  have h0 : cl P.E M (P.pullback P.p) = 0 :=
    (hT.eq_zero_iff _ _).2 ⟨pullback.lift (𝟙 P.E) (𝟙 P.E) rfl, pullback.lift_snd _ _ _⟩
  rw [h0, hP] at hQ
  exact ⟨P.E, P.p, P.isFinite_p, P.etale_p, ⟨P.surj⟩, hQ.symm⟩

section Step5

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Step5

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

lemma eq_zero_of_conj {A A' B B' : C} (a : A ≅ A') (b : B ≅ B') {n : ℕ} (x : Ext.{w} A' B n)
    (h : (Ext.mk₀ a.hom).comp (x.comp (Ext.mk₀ b.hom) (add_zero n)) (zero_add n) = 0) : x = 0 := by
  have e : x = (Ext.mk₀ a.inv).comp (((Ext.mk₀ a.hom).comp (x.comp (Ext.mk₀ b.hom) (add_zero n))
      (zero_add n)).comp (Ext.mk₀ b.inv) (add_zero n)) (zero_add n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  rw [e, h, Ext.zero_comp, Ext.comp_zero]

lemma comp_mk₀_nsmul_id {A B : C} {n : ℕ} (x : Ext.{w} A B n) (N : ℕ) :
    x.comp (Ext.mk₀ (N • 𝟙 B)) (add_zero n) = N • x := by
  induction N with
  | zero => rw [zero_nsmul, zero_nsmul, Ext.mk₀_zero, Ext.comp_zero]
  | succ N ih => rw [succ_nsmul, succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id]

lemma mk₀_nsmul_id_comp {A B : C} {n : ℕ} (x : Ext.{w} A B n) (N : ℕ) :
    (Ext.mk₀ (N • 𝟙 A)).comp x (zero_add n) = N • x := by
  induction N with
  | zero => rw [zero_nsmul, zero_nsmul, Ext.mk₀_zero, Ext.zero_comp]
  | succ N ih => rw [succ_nsmul, succ_nsmul, Ext.mk₀_add, Ext.add_comp, ih, Ext.mk₀_id_comp]

omit [HasExt.{w} C] in
lemma map_nsmul_id {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive] (N : ℕ)
    (X : C) : G.map (N • 𝟙 X) = N • 𝟙 (G.obj X) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

end Gen

theorem exists_restr_kill_H1 {V : Scheme.{0}} (M : Ab.{1}) [Finite M]
    {A L : SmallEtaleAbelianSheaf V} (eA : A ≅ const V ZAb) (eL : L ≅ const V M)
    (x : Ext A L 1) : ∃ (V' : Scheme.{0}) (π : V' ⟶ V) (_ : AlgebraicGeometry.Etale π),
      IsFinite π ∧ Surjective π ∧ x.mapExactFunctor (restr π) = 0 := by
  let a : freeSheaf (smallEtaleSiteTopology V) (topEtale V) ≅ A :=
    freeSheafTerminalIso _ (termIsTerminal V) ≪≫ eA.symm
  let ξ : H1 V M := (Ext.mk₀ a.hom).comp (x.comp (Ext.mk₀ eL.hom) (add_zero 1)) (zero_add 1)
  obtain ⟨E, π, hfin, het, hsurj, hπ⟩ := exists_finiteEtale_res1_eq_zero M ξ
  refine ⟨E, π, het, hfin, hsurj, ?_⟩
  haveI : IsIso (GabberAffine.tau π) := by unfold GabberAffine.tau; infer_instance
  have h0 : ((Ext.mk₀ (GabberAffine.tau π)).comp (ξ.mapExactFunctor (smallEtalePullback π))
      (zero_add 1)).comp (Ext.mk₀ (constIso π M).hom) (add_zero 1) = 0 := hπ
  rw [Ext.comp_assoc_of_third_deg_zero] at h0
  have h1 := eq_zero_of_conj (asIso (GabberAffine.tau π)) (constIso π M) _ h0
  simp only [ξ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at h1
  have h2 := eq_zero_of_conj ((smallEtalePullback π).mapIso a)
    ((smallEtalePullback π).mapIso eL) _ h1
  have h3 := mapExactFunctor_natIso (restr π) (smallEtalePullback π) (restrIsoPullback π) x
  rw [h2] at h3
  exact eq_zero_of_conj ((restrIsoPullback π).app A).symm ((restrIsoPullback π).app L) _ h3

theorem restr_comp_eq_zero {U U₁ U₂ : Scheme.{0}} (π₁ : U₁ ⟶ U) (π₂ : U₂ ⟶ U₁)
    [AlgebraicGeometry.Etale π₁] [AlgebraicGeometry.Etale π₂] {A B : SmallEtaleAbelianSheaf U}
    {n : ℕ} (y : Ext A B n) (h : (y.mapExactFunctor (restr π₁)).mapExactFunctor (restr π₂) = 0) :
    y.mapExactFunctor (restr (π₂ ≫ π₁)) = 0 := by
  have e := mapExactFunctor_natIso (restr (π₂ ≫ π₁)) (restr π₁ ⋙ restr π₂)
    (restrCompIso π₂ π₁) y
  rw [mapExactFunctor_functor_comp, h] at e
  exact eq_zero_of_conj ((restrCompIso π₂ π₁).app A).symm ((restrCompIso π₂ π₁).app B) _ e

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma SQ_shortExact (ν : ℕ) : (SQ ℓ ν).ShortExact where
  exact := SQ_exact ℓ ν
  mono_f := SQ_mono ℓ ν
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    have e : ∀ z : ToType (qAb ℓ), ((ℓ ^ (ν + 1)) • 𝟙 (qAb ℓ)) z = (ℓ ^ (ν + 1)) • z := fun z ↦ by
      simp [AddCommGrpCat.hom_nsmul]
    rintro ⟨a⟩
    refine ⟨ULift.up (DivisibleBy.div a ((ℓ ^ (ν + 1) : ℕ) : ℤ)), (e _).trans ?_⟩
    change ULift.up ((ℓ ^ (ν + 1)) • DivisibleBy.div a ((ℓ ^ (ν + 1) : ℕ) : ℤ)) = ULift.up a
    rw [← natCast_zsmul, DivisibleBy.div_cancel a (by exact_mod_cast ell_pow_ne_zero ℓ (ν + 1))]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

set_option maxHeartbeats 400000 in

/-- Ext¹ classes die on a finite étale cover -/
theorem _root_.solution (ν : ℕ) {U : Scheme.{0}}
    (y : Ext (const U (Lam.{0} ℓ ν)) (qSh ℓ U) 1) :
    ∃ (U' : Scheme.{0}) (π : U' ⟶ U) (_ : AlgebraicGeometry.Etale π), IsFinite π ∧
      Surjective π ∧ y.mapExactFunctor (restr π) = 0 := by
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨ell_pow_ne_zero ℓ _⟩
  haveI : Finite (ToType (Lam.{0} ℓ ν)) := by
    change Finite (ULift (ZMod (ℓ ^ (ν + 1)))); infer_instance
  have hSQ := (SQ_shortExact ℓ ν).map_of_exact (F U)
  have hSZ := piSh_shortExact ℓ U ν

  have hmy : y.comp (Ext.mk₀ ((SQ ℓ ν).map (F U)).g) (add_zero 1) = 0 := by
    change y.comp (Ext.mk₀ ((F U).map ((ℓ ^ (ν + 1)) • 𝟙 (qAb ℓ)))) (add_zero 1) = 0
    rw [F_map_nsmul, comp_mk₀_nsmul_id, ← mk₀_nsmul_id_comp]
    change (Ext.mk₀ ((ℓ ^ (ν + 1)) • 𝟙 ((F U).obj (Lam.{0} ℓ ν)))).comp y (zero_add 1) = 0
    rw [← F_map_nsmul, lam_nsmul_eq_zero, Functor.map_zero, Ext.mk₀_zero, Ext.zero_comp]
  obtain ⟨z, hz⟩ : ∃ z : Ext (const U (Lam.{0} ℓ ν)) (const U (Lam.{0} ℓ ν)) 1,
      z.comp (Ext.mk₀ ((F U).map (iotaQ ℓ ν))) (add_zero 1) = y :=
    Ext.covariant_sequence_exact₂ _ hSQ y hmy

  obtain ⟨U₁, π₁, het₁, hfin₁, hsurj₁, hw⟩ := exists_restr_kill_H1 (Lam.{0} ℓ ν) (Iso.refl _)
    (Iso.refl _) ((Ext.mk₀ (piSh ℓ U ν)).comp z (zero_add 1))
  haveI := hfin₁
  haveI : (restr π₁).Additive := Functor.additive_of_preserves_binary_products _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hw
  let Zs := (F U).obj ZAb
  let Λs := const U (Lam.{0} ℓ ν)
  let Qs := qSh ℓ U
  let R₁ := restr π₁
  have hSZ₁ := hSZ.map_of_exact R₁
  have hSQ₁ := hSQ.map_of_exact R₁
  let E₁ : Ext (R₁.obj Λs) (R₁.obj Zs) 1 := hSZ₁.extClass
  let EQ₁ : Ext (R₁.obj Qs) (R₁.obj Λs) 1 := hSQ₁.extClass
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Ext (R₁.obj Zs) (R₁.obj Λs) 0,
      E₁.comp h₀ (add_zero 1) = z.mapExactFunctor R₁ :=
    Ext.contravariant_sequence_exact₃ hSZ₁ _ (z.mapExactFunctor R₁) hw (add_zero 1)

  let u : Ext (R₁.obj Zs) (R₁.obj Qs) 0 :=
    h₀.comp (Ext.mk₀ (R₁.map ((F U).map (iotaQ ℓ ν)))) (add_zero 0)
  have hy₁ : y.mapExactFunctor R₁ = E₁.comp u (add_zero 1) := by
    rw [← hz, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← hh₀,
      Ext.comp_assoc_of_third_deg_zero]
  obtain ⟨U₂, π₂, het₂, hfin₂, hsurj₂, hδ⟩ := exists_restr_kill_H1 (Lam.{0} ℓ ν)
    ((restrIsoPullback π₁).app _ ≪≫ constIso π₁ ZAb)
    ((restrIsoPullback π₁).app _ ≪≫ constIso π₁ (Lam.{0} ℓ ν)) (u.comp EQ₁ (zero_add 1))
  haveI := hfin₂
  let R₂ := restr π₂
  haveI : R₂.Additive := Functor.additive_of_preserves_binary_products _
  have hSZ₂ := hSZ₁.map_of_exact R₂
  have hSQ₂ := hSQ₁.map_of_exact R₂
  let E₂ : Ext (R₂.obj (R₁.obj Λs)) (R₂.obj (R₁.obj Zs)) 1 := hSZ₂.extClass
  let EQ₂ : Ext (R₂.obj (R₁.obj Qs)) (R₂.obj (R₁.obj Λs)) 1 := hSQ₂.extClass
  have hE₂ : E₁.mapExactFunctor R₂ = E₂ := by exact Ext.mapExactFunctor_extClass _ hSZ₁
  have hEQ₂ : EQ₁.mapExactFunctor R₂ = EQ₂ := by exact Ext.mapExactFunctor_extClass _ hSQ₁
  rw [Ext.mapExactFunctor_comp, hEQ₂] at hδ
  obtain ⟨g, hg⟩ : ∃ g : Ext (R₂.obj (R₁.obj Zs)) (R₂.obj (R₁.obj Qs)) 0,
      g.comp (Ext.mk₀ (R₂.map (R₁.map ((F U).map ((ℓ ^ (ν + 1)) • 𝟙 (qAb ℓ)))))) (add_zero 0) =
        u.mapExactFunctor R₂ :=
    Ext.covariant_sequence_exact₃ _ hSQ₂ (u.mapExactFunctor R₂) (zero_add 1) hδ
  have hz2 : E₂.comp (Ext.mk₀ (R₂.map (R₁.map ((ℓ ^ (ν + 1)) • 𝟙 Zs)))) (add_zero 1) = 0 := by
    exact hSZ₂.extClass_comp
  rw [map_nsmul_id, map_nsmul_id] at hz2
  have hfinal : (y.mapExactFunctor R₁).mapExactFunctor R₂ = 0 := by
    rw [hy₁, Ext.mapExactFunctor_comp, hE₂, ← hg, F_map_nsmul, map_nsmul_id, map_nsmul_id,
      comp_mk₀_nsmul_id, ← mk₀_nsmul_id_comp, ← Ext.comp_assoc_of_second_deg_zero, hz2,
      Ext.zero_comp]
  haveI := hsurj₁
  haveI := hsurj₂
  exact ⟨U₂, π₂ ≫ π₁, inferInstance, inferInstance, inferInstance,
    restr_comp_eq_zero π₁ π₂ y hfinal⟩

end WeilConjectures.PoincareDuality.ConstKill
end

end
