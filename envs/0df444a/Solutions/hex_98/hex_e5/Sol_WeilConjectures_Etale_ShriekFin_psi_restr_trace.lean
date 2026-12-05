-- Prove2me | solution 1 for WeilConjectures.Etale.ShriekFin.psi_restr_trace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:14.740681+00:00
-- url     : https://prove2.me/submissions/e0ff36f6-221f-48b5-beaa-e6acbd0e36ca

import Mathlib
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2
import Theorems.hex_e4.hex_11.Thm_WeilConjectures_Etale_ShriekFin_exists_factor_cV
import Theorems.hex_81.hex_11.Thm_WeilConjectures_Etale_ShriekFin_psi_graph
import Theorems.hex_98.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_splitNbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShriekFin.psi_restr_trace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Theta

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- Triangle identity for the trace adjunction of a finite étale map, first form -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf X) :
    (psi π).app ((restr π).obj G) ≫ (restr π).map (TraceFormula.Finiteness.trace π G) = 𝟙 _ := by
  ext ⟨V⟩ a
  change TraceFormula.Finiteness.trApp π G ((etaleMap π).obj V)
    (((psi π).app ((restr π).obj G)).hom.app (op V) a) = a
  apply TraceFormula.Finiteness.trApp_eq_of_isTr
  intro Ω _ _ s x
  let t₀ : FibPt π s := ⟨x.left ≫ V.hom, by rw [Category.assoc]; exact Over.w x⟩
  dsimp only [TraceFormula.Finiteness.germ]
  rw [finsum_eq_single _ t₀]
  · let z : Spec (.of Ω) ⟶ pullback (V.hom ≫ π) π := (TraceFormula.Finiteness.liftPtX π t₀ x).left
    have h1 : z ≫ pullback.snd (V.hom ≫ π) π = t₀.1 :=
      fibLift_snd (V := (etaleMap π).obj V) π s x.left (Over.w x) t₀
    have h2 : z ≫ pullback.fst (V.hom ≫ π) π = x.left :=
      fibLift_fst (V := (etaleMap π).obj V) π s x.left (Over.w x) t₀
    have hg := eq_graph_of π V.hom z (by rw [h1, ← Category.assoc, h2]; rfl)
    rw [h2] at hg
    have hpt : TraceFormula.Finiteness.liftPtX π t₀ x =
        (Scheme.pointSmallEtale s).fiber.map ((etaleMap π).map (graph π V)) x :=
      Over.OverMorphism.ext hg
    have hga : G.obj.map ((etaleMap π).map (graph π V)).op
        (((psi π).app ((restr π).obj G)).hom.app (op V) a) = a :=
      psi_graph π ((restr π).obj G) V a
    rw [hpt]
    refine Eq.trans ?_ ((Scheme.pointSmallEtale s).toPresheafFiber_w_apply
      ((etaleMap π).map (graph π V)) x G.obj _)
    rw [hga]
  · intro t ht
    let z : Spec (.of Ω) ⟶ pullback (V.hom ≫ π) π := (TraceFormula.Finiteness.liftPtX π t x).left
    have h1 : z ≫ pullback.snd (V.hom ≫ π) π = t.1 :=
      fibLift_snd (V := (etaleMap π).obj V) π s x.left (Over.w x) t
    have h2 : z ≫ pullback.fst (V.hom ≫ π) π = x.left :=
      fibLift_fst (V := (etaleMap π).obj V) π s x.left (Over.w x) t
    have h : z ≫ pullback.snd (V.hom ≫ π) π ≠ z ≫ pullback.fst (V.hom ≫ π) π ≫ V.hom := by
      intro e
      apply ht
      apply Subtype.ext
      rw [h1, ← Category.assoc, h2] at e
      exact e
    obtain ⟨z', hz'⟩ := exists_factor_cV π V.hom z h
    have hz'' : z' ≫ (cV π V).left = z := hz'.symm
    let y : (Scheme.pointSmallEtale s).fiber.obj ((etaleMap π).obj
        ((etaleMap (pullback.snd π π)).obj
          ((etaleMap (jCompl (pullback.diagonal π))).obj (CV π V)))) :=
      Over.homMk z' (by
        have e1 := congrArg (fun m ↦ z' ≫ (m ≫ π)) (MorphismProperty.Over.w (cV π V)).symm
        have e2 : z' ≫ (((cV π V).left ≫ (WV π V).hom) ≫ π) = z ≫ ((WV π V).hom ≫ π) := by
          rw [← hz'']
          exact (congrArg (z' ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
        exact e1.trans (e2.trans (Over.w (TraceFormula.Finiteness.liftPtX π t x))))
    have hy : TraceFormula.Finiteness.liftPtX π t x =
        (Scheme.pointSmallEtale s).fiber.map ((etaleMap π).map (cV π V)) y :=
      Over.OverMorphism.ext hz'
    have hz0 : G.obj.map ((etaleMap π).map (cV π V)).op
        (((psi π).app ((restr π).obj G)).hom.app (op V) a) = 0 :=
      psi_cV π ((restr π).obj G) V a
    rw [hy]
    refine ((Scheme.pointSmallEtale s).toPresheafFiber_w_apply ((etaleMap π).map (cV π V)) y
      G.obj _).symm.trans ?_
    rw [hz0, map_zero]

end Theta

end WeilConjectures.Etale.ShriekFin
end

end
