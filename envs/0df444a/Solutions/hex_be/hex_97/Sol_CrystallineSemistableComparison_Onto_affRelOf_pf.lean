-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.affRelOf_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:43:29.988301+00:00
-- url     : https://prove2.me/submissions/54960d0e-d76e-4401-80ba-32448ff89bb4

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Theorems.hex_63.hex_8a.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_les_one
import Theorems.hex_cf.hex_8b.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_surj
import Theorems.hex_01.hex_46.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_exact
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe w w' w''
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open AffineRelativeForms
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : AffRelOf := by
  intro hSite hOn hAff hNat hForm K _ _ W Z q i _ hQ V d d' hc hc' a
  have : Mono i := inferInstance
  have hS := hSite K W Z W q i i
  have h0 : ∀ T, inU (i ≫ q) (i ⁻¹ᵁ V) T → inU q V ((smS i rfl).G.obj T) := fun T h => (hS.2.2.2.2.1 V T).1 h
  have h2 : ∀ T, inU q V ((smS i rfl).G.obj T) → inU (i ≫ q) (i ⁻¹ᵁ V) T := fun T h => (hS.2.2.2.2.1 V T).2 h
  have hOnW : ∀ T, On q i ((smS i rfl).G.obj T) := by
    intro T
    refine (hS.2.2.2.2.2 T).1 ?_
    obtain ⟨w, hw⟩ : ∃ w, w = pt (γ := dividedPowersBot K) (p := 0) (q := i ≫ q) (κ := Ideal.Quotient.mk ⊥) T := ⟨_, rfl⟩
    exact ⟨pullback.lift w w rfl, by rw [pullback.lift_snd, hw]⟩
  have h1 : ∀ T, inU (i ≫ q) (i ⁻¹ᵁ V) T → (inU q V ⊓ On q i) ((smS i rfl).G.obj T) :=
    fun T h => show inU q V _ ∧ On q i _ from ⟨h0 T h, hOnW T⟩
  have hBij := hOn K W Z q i (inU q V) (inU (i ≫ q) (i ⁻¹ᵁ V)) h1 h2 a
  obtain ⟨hVsub, e0, he0, he0b⟩ := hAff K Z q V d hc a
  obtain ⟨hWsub, e', he', he'b⟩ := hAff K W (i ≫ q) (i ⁻¹ᵁ V) d' hc' a
  obtain ⟨φ, hφ, hnat⟩ := hNat K Z W q (i ≫ q) i rfl V (i ⁻¹ᵁ V) le_rfl h0
  have hφs : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := i.app_surjective V hc.some.affine y
    exact ⟨x, by rw [hφ, Scheme.Hom.appLE_eq_app]; exact hx⟩
  have hFL := ((hForm K (Sec q V) (Sec (i ≫ q) (i ⁻¹ᵁ V)) a).2 φ).2.2 hφs
  have hker : RingHom.ker φ = (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) := by
    ext g
    show g ∈ RingHom.ker φ ↔ g ∈ RingHom.ker (i.app V).hom
    rw [RingHom.mem_ker, RingHom.mem_ker, hφ, Scheme.Hom.appLE_eq_app]
    exact Iff.rfl
  have hle : inU q V ⊓ On q i ≤ inU q V := fun T h => h.1
  have hcomp : ∀ n x, (morV i rfl a h1).pull n ((resU (G q a) hle).hom.mapH n x) = (morV i rfl a h0).pull n x := by
    intro n x
    obtain ⟨z, hz, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ n).1 x
    rfl
  have hM : ∀ j, j ≠ a → Subsingleton ((CH.cx ((inU q V ⊓ On q i).ι ⋙ G q a)).H j) := by
    intro j hj
    have := hWsub j hj
    exact (hBij j).1.subsingleton
  have hga : Function.Surjective ((resU (G q a) hle).hom.mapH a) := by
    intro y
    obtain ⟨ω', hω'⟩ := he'b.2 ((morV i rfl a h1).pull a y)
    obtain ⟨ω, rfl⟩ := hFL.1 ω'
    refine ⟨e0 ω, (hBij a).1 ?_⟩
    rw [hcomp, hnat a e0 e' he0 he' ω]
    exact hω'
  have key : ∀ ι : Cx.Hom (RC (G q a) (inU q V) hQ) (CH.cx ((inU q V).ι ⋙ G q a)) (RingHom.id K),
      (∀ n x, ι.f n x = x.1) →
      (∀ j, j ≠ a → Subsingleton ((RC (G q a) (inU q V) hQ).H j)) ∧ Function.Injective (ι.mapH a) ∧
        ∀ x, x ∈ Set.range (ι.mapH a) ↔ (resU (G q a) hle).hom.mapH a x = 0 := by
    intro ι hι
    exact les_one ι (resU (G q a) hle).hom
      (fun n x y h => Subtype.ext (by rw [← hι, ← hι]; exact h))
      (fun n => res_exact (G q a) (inU q V) (On q i) hQ hle ι hι n)
      (fun n => res_surj (G q a) (inU q V) (On q i) hQ hle n) a hVsub hM hga
  let ι0 : Cx.Hom (RC (G q a) (inU q V) hQ) (CH.cx ((inU q V).ι ⋙ G q a)) (RingHom.id K) :=
    ⟨fun n => (relS ((inU q V).ι ⋙ G q a) (fun T => On q i T.obj) n).subtype, fun n x => rfl⟩
  refine ⟨(key ι0 fun _ _ => rfl).1, fun e he ι hι => ⟨(key ι hι).2.1, fun ω => ?_⟩⟩
  rw [(key ι hι).2.2, ← hker, ← hFL.2 ω]
  constructor
  · intro h
    apply he'b.1
    rw [← hnat a e e' he he' ω, ← hcomp, h, map_zero, map_zero]
  · intro h
    apply (hBij a).1
    rw [hcomp, hnat a e e' he he' ω, h, map_zero, map_zero]
end CrystallineSemistableComparison.Onto
