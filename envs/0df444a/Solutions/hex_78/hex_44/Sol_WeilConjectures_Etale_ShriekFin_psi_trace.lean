-- Prove2me | solution 1 for WeilConjectures.Etale.ShriekFin.psi_trace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:15.596586+00:00
-- url     : https://prove2.me/submissions/1241370d-27d8-4a5d-9445-2c2b9fc7e06f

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
# Solution of `WeilConjectures.Etale.ShriekFin.psi_trace`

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

/-- Triangle identity for the trace adjunction of a finite étale map, second form -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward π).map ((psi π).app F) ≫
      TraceFormula.Finiteness.trace π ((smallEtalePushforward π).obj F) = 𝟙 _ := by
  ext ⟨W⟩ a
  change TraceFormula.Finiteness.trApp π _ W
    (((psi π).app F).hom.app (op ((smallEtaleBaseChange π).obj W)) a) = a
  apply TraceFormula.Finiteness.trApp_eq_of_isTr
  intro Ω _ _ s x
  have : Finite (FibPt π s) := fibPt_finite
  let V := (smallEtaleBaseChange π).obj W
  apply stalkHom_injective (f := π) (s := s) F
  funext t'
  change (stalkMap π s F t') ((Scheme.pointSmallEtale s).toPresheafFiber W x
      ((smallEtalePushforward π).obj F).obj a) =
    (stalkMap π s F t') (∑ᶠ t : FibPt π s, (Scheme.pointSmallEtale s).toPresheafFiber
      (TraceFormula.Finiteness.bcE π W) (TraceFormula.Finiteness.liftPtX π t x) ((smallEtalePushforward π).obj F).obj
        (((psi π).app F).hom.app (op V) a))
  rw [map_finsum _ (Set.toFinite _)]
  refine (toPresheafFiber_stalkMap_apply π s F t' W x a).trans (Eq.trans ?_
    (finsum_congr fun t ↦ (toPresheafFiber_stalkMap_apply π s F t' _ _ _).symm))
  have h3 : (liftPt π s t' x).left ≫ V.hom = t'.1 := fibLift_snd (V := W) π s x.left (Over.w x) t'
  rw [finsum_eq_single _ t']
  · let z : Spec (.of Ω) ⟶ pullback (V.hom ≫ π) π :=
      (liftPt π s t' (TraceFormula.Finiteness.liftPtX π t' x)).left
    have h1 : z ≫ pullback.snd (V.hom ≫ π) π = t'.1 :=
      fibLift_snd (V := TraceFormula.Finiteness.bcE π W) π s (TraceFormula.Finiteness.liftPtX π t' x).left
        (Over.w (TraceFormula.Finiteness.liftPtX π t' x)) t'
    have h2 : z ≫ pullback.fst (V.hom ≫ π) π = (liftPt π s t' x).left :=
      fibLift_fst (V := TraceFormula.Finiteness.bcE π W) π s (TraceFormula.Finiteness.liftPtX π t' x).left
        (Over.w (TraceFormula.Finiteness.liftPtX π t' x)) t'
    have hg := eq_graph_of π V.hom z (by rw [h1, ← Category.assoc, h2]; exact h3.symm)
    rw [h2] at hg
    have hpt : liftPt π s t' (TraceFormula.Finiteness.liftPtX π t' x) =
        (Scheme.pointSmallEtale t'.1).fiber.map (graph π V) (liftPt π s t' x) :=
      Over.OverMorphism.ext hg
    rw [hpt]
    refine Eq.trans ?_ ((Scheme.pointSmallEtale t'.1).toPresheafFiber_w_apply (graph π V)
      (liftPt π s t' x) F.obj _)
    rw [psi_graph]
    rfl
  · intro t ht
    let z : Spec (.of Ω) ⟶ pullback (V.hom ≫ π) π :=
      (liftPt π s t' (TraceFormula.Finiteness.liftPtX π t x)).left
    have h1 : z ≫ pullback.snd (V.hom ≫ π) π = t'.1 :=
      fibLift_snd (V := TraceFormula.Finiteness.bcE π W) π s (TraceFormula.Finiteness.liftPtX π t x).left
        (Over.w (TraceFormula.Finiteness.liftPtX π t x)) t'
    have h2 : z ≫ pullback.fst (V.hom ≫ π) π = (TraceFormula.Finiteness.liftPtX π t x).left :=
      fibLift_fst (V := TraceFormula.Finiteness.bcE π W) π s (TraceFormula.Finiteness.liftPtX π t x).left
        (Over.w (TraceFormula.Finiteness.liftPtX π t x)) t'
    have h4 : (TraceFormula.Finiteness.liftPtX π t x).left ≫ V.hom = t.1 :=
      fibLift_snd (V := W) π s x.left (Over.w x) t
    have h : z ≫ pullback.snd (V.hom ≫ π) π ≠ z ≫ pullback.fst (V.hom ≫ π) π ≫ V.hom := by
      intro e
      apply ht
      apply Subtype.ext
      rw [h1, ← Category.assoc, h2] at e
      exact (e.trans h4).symm
    obtain ⟨z', hz'⟩ := exists_factor_cV π V.hom z h
    have hz'' : z' ≫ (cV π V).left = z := hz'.symm
    let y : (Scheme.pointSmallEtale t'.1).fiber.obj ((etaleMap (pullback.snd π π)).obj
        ((etaleMap (jCompl (pullback.diagonal π))).obj (CV π V))) :=
      Over.homMk z' (by
        have e1 := congrArg (z' ≫ ·) (MorphismProperty.Over.w (cV π V)).symm
        have e2 : z' ≫ ((cV π V).left ≫ (WV π V).hom) = z ≫ (WV π V).hom := by
          rw [← hz'']; exact (Category.assoc _ _ _).symm
        exact e1.trans (e2.trans (Over.w (liftPt π s t' (TraceFormula.Finiteness.liftPtX π t x)))))
    have hy : liftPt π s t' (TraceFormula.Finiteness.liftPtX π t x) =
        (Scheme.pointSmallEtale t'.1).fiber.map (cV π V) y :=
      Over.OverMorphism.ext hz'
    rw [hy]
    refine ((Scheme.pointSmallEtale t'.1).toPresheafFiber_w_apply (cV π V) y F.obj _).symm.trans ?_
    rw [psi_cV]
    exact map_zero _

end Theta

end WeilConjectures.Etale.ShriekFin
end

end
