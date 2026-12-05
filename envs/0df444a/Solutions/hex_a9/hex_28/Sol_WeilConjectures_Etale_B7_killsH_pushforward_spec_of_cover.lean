-- Prove2me | solution 1 for WeilConjectures.Etale.B7.killsH_pushforward_spec_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:12.538133+00:00
-- url     : https://prove2.me/submissions/393a40c8-06a2-4a60-b026-e4f82f3087cc

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Theorems.hex_a4.hex_47.Thm_WeilConjectures_Etale_TorsionKilling_mono_unit_of_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.killsH_pushforward_spec_of_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

variable {A : Type u} [CommRing A] (I : Ideal A)

set_option maxHeartbeats 1600000 in

/-- The killing property for a pushforward from an affine finite cover -/
theorem _root_.solution (n : ℕ) {B : Type u} [CommRing B] [Algebra A B]
    [Module.Finite A B] {Y : Scheme.{u}} (e : Y ≅ Torsor.SpecR B) (M : Ab.{u + 1})
    [Finite (ToType M)] (hcov : CoverKills B (I.map (algebraMap A B)) n M) :
    KillsH I n ((smallEtalePushforward (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (const Y M)) := by
  intro ξ
  classical
  let J : Ideal B := I.map (algebraMap A B)
  let i := HenselPair.specMk I
  let π : Y ⟶ Spec (CommRingCat.of A) := e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))
  let YZ := Torsor.SpecR (B ⧸ J)
  let jZ : YZ ⟶ Y := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ e.inv
  let πZ : YZ ⟶ Spec (CommRingCat.of (A ⧸ I)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) (B ⧸ J)))
  have hsq : IsPullback jZ πZ π i :=
    (TorsionKilling.isPullback_quotient A B I).of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp [jZ]; rfl) (by simp [πZ]; rfl) (by simp [π]) (by simp [i])
  have : IsFinite π := by dsimp only [π]; infer_instance
  have : IsFinite πZ := MorphismProperty.of_isPullback (P := @IsFinite) hsq ‹_›
  let M' := const Y M

  let x := ξ.comp (Ext.mk₀ ((bcMap hsq).app M')) (add_zero n)
  let η₀ := extAdj (smallEtalePullbackPushforwardAdjunction πZ) _
    ((smallEtalePullback jZ).obj M') n x
  let η := (Ext.mk₀ (GabberAffine.tau πZ)).comp η₀ (zero_add n)

  obtain ⟨C, _, _, hCfin, hlift, hC⟩ := hcov (η.comp (Ext.mk₀ (constIso jZ M).hom) (add_zero n))
  let w : Torsor.SpecR ((B ⧸ J) ⊗[B] C) ⟶ YZ :=
    Spec.map (CommRingCat.ofHom (algebraMap (B ⧸ J) ((B ⧸ J) ⊗[B] C)))
  have hw : η.mapExactFunctor (smallEtalePullback w) = 0 := by
    have h1 : (η.comp (Ext.mk₀ (constIso jZ M).hom) (add_zero n)).comp
        (Ext.mk₀ (constIso jZ M).inv) (add_zero n) = η := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
    rw [← h1, Ext.mapExactFunctor_comp, hC, Ext.zero_comp]

  let ρ : Torsor.SpecR C ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ e.inv
  let j' : Torsor.SpecR ((B ⧸ J) ⊗[B] C) ⟶ Torsor.SpecR C := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : C →+* (B ⧸ J) ⊗[B] C))
  have hsq' : IsPullback j' w ρ jZ :=
    (TorsionKilling.isPullback_tensor B C J).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp [j']) (by simp [w]) (by simp [ρ]) (by simp [jZ])
  have : IsFinite ρ := by dsimp only [ρ]; infer_instance
  have : IsFinite w := by dsimp only [w]; infer_instance
  let u := (smallEtalePullbackPushforwardAdjunction ρ).unit.app M'
  have hu : Mono u := mono_unit_of_lift ρ (fun Ω _ _ s ↦ by
    obtain ⟨t, ht⟩ := hlift.exists_lift (s ≫ e.hom)
    refine ⟨t, ?_⟩
    change t ≫ Spec.map _ ≫ e.inv = s
    rw [← Category.assoc, ht, Category.assoc, e.hom_inv_id, Category.comp_id]) M'
  let m := (smallEtalePushforward π).map u
  have hm : Mono m := by dsimp only [m]; infer_instance
  refine ⟨_, m, Nat.card (ToType M), hm, Nat.card_pos, ?_, ?_⟩
  · exact nsmul_id_map (smallEtalePushforward π) (nsmul_id_map (smallEtalePushforward ρ)
      (nsmul_id_map (smallEtalePullback ρ) (nsmul_id_const M)))

  let P := (smallEtalePullback j').obj ((smallEtalePullback ρ).obj M')
  let ψ : (smallEtalePullback jZ).obj M' ⟶ (smallEtalePushforward w).obj P :=
    (smallEtalePullback jZ).map u ≫ (bcMap hsq').app ((smallEtalePullback ρ).obj M')
  have hψ : η.comp (Ext.mk₀ ψ) (add_zero n) = 0 := by
    apply (extAdj_bijective (smallEtalePullbackPushforwardAdjunction w) _ P n).1
    rw [extAdj_comp_mk₀_eq_zero _ η hw ψ, map_zero]
  have hx : x.comp (Ext.mk₀ ((smallEtalePushforward πZ).map ψ)) (add_zero n) = 0 := by
    apply (extAdj_bijective (smallEtalePullbackPushforwardAdjunction πZ) _ _ n).1
    rw [map_zero, extAdj_comp_mk₀]
    have h1 : (Ext.mk₀ (GabberAffine.tau πZ)).comp (η₀.comp (Ext.mk₀ ψ) (add_zero n))
        (zero_add n) = 0 := by
      rw [← Ext.comp_assoc_of_third_deg_zero]
      exact hψ
    have h2 := congrArg (fun y ↦ (Ext.mk₀ (inv (GabberAffine.tau πZ))).comp y (zero_add n)) h1
    simp only [Ext.comp_zero] at h2
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.mk₀_id_comp] at h2
    exact h2
  let β := (bcMap hsq).app ((smallEtalePushforward ρ).obj ((smallEtalePullback ρ).obj M')) ≫
    (smallEtalePushforward πZ).map ((bcMap hsq').app ((smallEtalePullback ρ).obj M'))
  have hβ : IsIso β := by dsimp only [β]; infer_instance
  have hnat : (smallEtalePullback i).map m ≫ β =
      (bcMap hsq).app M' ≫ (smallEtalePushforward πZ).map ψ := by
    have h := (bcMap hsq).naturality u
    dsimp only [Functor.comp_map, Functor.comp_obj] at h
    dsimp only [β, ψ, m]
    rw [← Category.assoc]
    erw [h]
    rw [Category.assoc, Functor.map_comp]
    rfl
  have key : ξ.comp (Ext.mk₀ ((smallEtalePullback i).map m ≫ β)) (add_zero n) = 0 := by
    rw [hnat, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact hx
  have h3 := congrArg (fun y ↦ y.comp (Ext.mk₀ (inv β)) (add_zero n)) key
  simp only [Ext.zero_comp] at h3
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id] at h3
  exact h3

end WeilConjectures.Etale.B7
end

end
