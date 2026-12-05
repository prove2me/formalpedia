-- Prove2me | solution 1 for WeilConjectures.P1Proper.Assembly.killsH1n_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:22.755676+00:00
-- url     : https://prove2.me/submissions/769d856a-8e8d-4968-89b2-f559238a5339

import Mathlib
import Definitions.hex_ab.hex_6a.Def_WeilConjectures_P1Proper_AssemblyKill
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Theorems.hex_a4.hex_47.Thm_WeilConjectures_Etale_TorsionKilling_mono_unit_of_lift
import Theorems.hex_fd.hex_8b.Thm_WeilConjectures_P1Proper_Torsor0A5G_surj_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.Assembly.killsH1n_pushforward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.P1Proper.Assembly.hasFiniteBiproducts_sheafA

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) (n : ℕ)

variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]

set_option maxHeartbeats 3200000 in

/-- Classes of a finite pushforward of a constant sheaf are killed -/
theorem _root_.solution {Y : Scheme.{0}} (π : Y ⟶ P1 A) [IsFinite π] (K : Ab.{1})
    [Finite K] (hK : n • 𝟙 K = 0) (hT : TorsorClassHyp K) (hE : ESurj0A48 A) :
    KillsH1n (iκ A) n ((smallEtalePushforward π).obj (const Y K)) := by
  intro ξ
  classical
  obtain ⟨cl, hcl⟩ := hT
  let i := iκ A
  let YZ := pullback π i
  let jZ : YZ ⟶ Y := pullback.fst π i
  let πZ : YZ ⟶ P1 (A ⧸ IsLocalRing.maximalIdeal A) := pullback.snd π i
  have hsq : IsPullback jZ πZ π i := IsPullback.of_hasPullback π i
  have : IsFinite πZ := MorphismProperty.pullback_snd _ _ ‹_›
  let f : Y ⟶ Spec (CommRingCat.of A) := π ≫ P1.π A
  let eZ : YZ ≅ fibre f := (isPullback_fibre π).isoPullback
  have heZ : eZ.hom ≫ fibreι f = jZ := (isPullback_fibre π).isoPullback_hom_fst
  let C := const Y K

  let x := ξ.comp (Ext.mk₀ ((bcMap hsq).app C)) (add_zero 1)
  let η₀ := extAdj (smallEtalePullbackPushforwardAdjunction πZ) _
    ((smallEtalePullback jZ).obj C) 1 x
  let η := (Ext.mk₀ (GabberAffine.tau πZ)).comp η₀ (zero_add 1)
  let η' : H1 YZ K := η.comp (Ext.mk₀ (constIso jZ K).hom) (add_zero 1)

  obtain ⟨Q, hQ⟩ := hcl.surj YZ η'
  let Q' := Q.pullback eZ.inv
  obtain ⟨E, p, hp, hpe, e, he⟩ := hE Y f inferInstance Q'.E Q'.p inferInstance inferInstance
  have hsurj : Function.Surjective p.base := surj_lift f p Q' e he
  let W := pullback p jZ
  let w : W ⟶ YZ := pullback.snd p jZ
  let j' : W ⟶ E := pullback.fst p jZ
  have hsq' : IsPullback j' w p jZ := IsPullback.of_hasPullback p jZ
  have : IsFinite w := MorphismProperty.pullback_snd _ _ ‹_›
  let l₀ : W ⟶ pullback p (fibreι f) := pullback.lift j' (w ≫ eZ.hom) (by
    rw [Category.assoc, heZ]
    exact pullback.condition)
  let s : W ⟶ Q.E := l₀ ≫ e.hom ≫ pullback.fst Q.p eZ.inv
  have hs : s ≫ Q.p = w := by
    have h1 : s ≫ Q.p = l₀ ≫ (e.hom ≫ Q'.p) ≫ eZ.inv := by
      simp only [s, Category.assoc]
      rw [pullback.condition]
      rfl
    rw [h1, he]
    simp [l₀, fibreMap]
  have h0 : cl W (Q.pullback w) = 0 :=
    (hcl.eq_zero_iff W _).2 ⟨pullback.lift s (𝟙 W) (by rw [hs, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  have h3 := hcl.pullback YZ W w Q (Q.pullback w) (pullback.fst Q.p w) (Q.isPullback_pullback w)
    (Q.act_pullback_fst w)
  rw [h0, hQ] at h3
  have h4 : ((Ext.mk₀ (GabberAffine.tau w)).comp
      (Ext.mapExactFunctor (smallEtalePullback w) η') (zero_add 1)).comp
        (Ext.mk₀ (constIso w K).hom) (add_zero 1) = 0 := h3.symm
  have hw' : Ext.mapExactFunctor (smallEtalePullback w) η' = 0 := by
    have h5 := congrArg (fun y ↦ ((Ext.mk₀ (inv (GabberAffine.tau w))).comp y (zero_add 1)).comp
      (Ext.mk₀ (constIso w K).inv) (add_zero 1)) h4
    simp only [Ext.comp_zero, Ext.zero_comp] at h5
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.comp_mk₀_id, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      IsIso.inv_hom_id, Ext.mk₀_id_comp] at h5
    exact h5
  have hηη : η = η'.comp (Ext.mk₀ (constIso jZ K).inv) (add_zero 1) := by
    simp only [η', Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.comp_mk₀_id]
  have hw : Ext.mapExactFunctor (smallEtalePullback w) η = 0 := by
    rw [hηη, Ext.mapExactFunctor_comp, hw', Ext.zero_comp]

  let u := (smallEtalePullbackPushforwardAdjunction p).unit.app C
  have hu : Mono u :=
    TorsionKilling.mono_unit_of_lift p (fun Ω _ _ s ↦ exists_lift_geomPoint p hsurj Ω s) C
  let m := (smallEtalePushforward π).map u
  have hm : Mono m := by dsimp only [m]; infer_instance
  refine ⟨_, m, hm, ?_, ?_⟩
  · exact TorsionKilling.nsmul_id_map (smallEtalePushforward π) (TorsionKilling.nsmul_id_map
      (smallEtalePushforward p) (TorsionKilling.nsmul_id_map (smallEtalePullback p)
        (TorsionKilling.nsmul_id_map (constantSheaf (smallEtaleSiteTopology Y) Ab.{1}) hK)))
  let P := (smallEtalePullback j').obj ((smallEtalePullback p).obj C)
  let ψ : (smallEtalePullback jZ).obj C ⟶ (smallEtalePushforward w).obj P :=
    (smallEtalePullback jZ).map u ≫ (bcMap hsq').app ((smallEtalePullback p).obj C)
  have hψ : η.comp (Ext.mk₀ ψ) (add_zero 1) = 0 := by
    apply (extAdj_bijective (smallEtalePullbackPushforwardAdjunction w) _ P 1).1
    rw [TorsionKilling.extAdj_comp_mk₀_eq_zero _ η hw ψ, map_zero]
  have hx : x.comp (Ext.mk₀ ((smallEtalePushforward πZ).map ψ)) (add_zero 1) = 0 := by
    apply (extAdj_bijective (smallEtalePullbackPushforwardAdjunction πZ) _ _ 1).1
    rw [map_zero, extAdj_comp_mk₀]
    have h1 : (Ext.mk₀ (GabberAffine.tau πZ)).comp (η₀.comp (Ext.mk₀ ψ) (add_zero 1))
        (zero_add 1) = 0 := by
      rw [← Ext.comp_assoc_of_third_deg_zero]
      exact hψ
    have h2 := congrArg (fun y ↦ (Ext.mk₀ (inv (GabberAffine.tau πZ))).comp y (zero_add 1)) h1
    simp only [Ext.comp_zero] at h2
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.mk₀_id_comp] at h2
    exact h2
  let β := (bcMap hsq).app ((smallEtalePushforward p).obj ((smallEtalePullback p).obj C)) ≫
    (smallEtalePushforward πZ).map ((bcMap hsq').app ((smallEtalePullback p).obj C))
  have hβ : IsIso β := by dsimp only [β]; infer_instance
  have hnat : (smallEtalePullback i).map m ≫ β =
      (bcMap hsq).app C ≫ (smallEtalePushforward πZ).map ψ := by
    have h := (bcMap hsq).naturality u
    dsimp only [Functor.comp_map, Functor.comp_obj] at h
    dsimp only [β, ψ, m]
    rw [← Category.assoc]
    erw [h]
    rw [Category.assoc, Functor.map_comp]
    rfl
  have key : ξ.comp (Ext.mk₀ ((smallEtalePullback i).map m ≫ β)) (add_zero 1) = 0 := by
    rw [hnat, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact hx
  have h6 := congrArg (fun y ↦ y.comp (Ext.mk₀ (inv β)) (add_zero 1)) key
  simp only [Ext.zero_comp] at h6
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id] at h6
  exact h6

end WeilConjectures.P1Proper.Assembly
end

end
