-- Prove2me | solution 1 for WeilConjectures.Etale.lerayCompactificationGraph_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:52.598152+00:00
-- url     : https://prove2.me/submissions/54c79eea-c1c2-4d21-8a65-93024f3cb2e4

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph
import Theorems.hex_c5.hex_65.Thm_WeilConjectures_Etale_exists_lift_image_of_isClosedImmersion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayCompactificationGraph_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)

namespace WeilConjectures.Etale

variable {K : Type} [Field K] {X Y P Q S X' Y' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
  (k : Y ⟶ Q) (q : Q ⟶ S) [IsProper q]
  [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
  (f : X ⟶ Y) (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = (f ≫ k) ≫ q)
  (w' : S' ⟶ Spec (.of K)) (j' : X' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p']
  (k' : Y' ⟶ Q') (q' : Q' ⟶ S') [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')] [TopologicalSpace.NoetherianSpace X']
  (f' : X' ⟶ Y') (hp' : LocallyProjective K p') (hq' : LocallyProjective K q')
  (h' : j' ≫ p' = (f' ≫ k') ≫ q')
  {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {v : S' ⟶ S}
  (hj : IsPullback vX j' j vP) (hk : vX ≫ (f ≫ k) = (f' ≫ k') ≫ vQ) (wP : vP ≫ p = p' ≫ v) (wQ : vQ ≫ q = q' ≫ v)

include hj hk wP wQ in

/-- The compactification graph of two models is functorial under base change -/
theorem _root_.solution :
    ∃ vT : (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').T ⟶
        (lerayCompactificationGraph w j p k q f hp hq h).T,
      vT ≫ (lerayCompactificationGraph w j p k q f hp hq h).a =
          (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').a ≫ vP ∧
        vT ≫ (lerayCompactificationGraph w j p k q f hp hq h).b =
          (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').b ≫ vQ ∧
        IsPullback vX (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').u
          (lerayCompactificationGraph w j p k q f hp hq h).u vT := by
  let G := lerayCompactificationGraph w j p k q f hp hq h
  let G' := lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h'
  let i := pullback.lift j (f ≫ k) h
  let i' := pullback.lift j' (f' ≫ k') h'
  let π : pullback p' q' ⟶ pullback p q := pullback.map p' q' p q vP vQ v wP.symm wQ.symm
  have πf : π ≫ pullback.fst p q = pullback.fst p' q' ≫ vP := pullback.lift_fst _ _ _
  have πs : π ≫ pullback.snd p q = pullback.snd p' q' ≫ vQ := pullback.lift_snd _ _ _
  have hπ : i' ≫ π = vX ≫ i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, πf, i, i', pullback.lift_fst_assoc, pullback.lift_fst]
      exact hj.w.symm
    · simp only [Category.assoc, πs, i, i', pullback.lift_snd_assoc, pullback.lift_snd]
      simpa only [Category.assoc] using hk.symm
  have hGT : G.T = i.image := rfl
  have hGu : G.u = i.toImage := rfl
  have hGa : G.a = i.imageι ≫ pullback.fst p q := rfl
  have hGb : G.b = i.imageι ≫ pullback.snd p q := rfl
  have hG'u : G'.u = i'.toImage := rfl
  have hG'a : G'.a = i'.imageι ≫ pullback.fst p' q' := rfl
  have hG'b : G'.b = i'.imageι ≫ pullback.snd p' q' := rfl
  have : IsClosedImmersion (pullback.fst π i.imageι) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  obtain ⟨l, hl⟩ := exists_lift_image_of_isClosedImmersion i' (pullback.fst π i.imageι)
    (pullback.lift i' (vX ≫ i.toImage)
      (by rw [hπ, Category.assoc, Scheme.Hom.toImage_imageι])) (pullback.lift_fst _ _ _)
  let vT : i'.image ⟶ i.image := l ≫ pullback.snd π i.imageι
  have hT : vT ≫ i.imageι = i'.imageι ≫ π := by
    change (l ≫ pullback.snd π i.imageι) ≫ i.imageι = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hl]
  have hw : vX ≫ i.toImage = i'.toImage ≫ vT := by
    rw [← cancel_mono i.imageι, Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, hT,
      ← Category.assoc, Scheme.Hom.toImage_imageι, hπ]
  refine ⟨vT, ?_, ?_, ?_⟩
  · change vT ≫ (i.imageι ≫ pullback.fst p q) = (i'.imageι ≫ pullback.fst p' q') ≫ vP
    rw [← Category.assoc, hT, Category.assoc, πf, Category.assoc]
  · change vT ≫ (i.imageι ≫ pullback.snd p q) = (i'.imageι ≫ pullback.snd p' q') ≫ vQ
    rw [← Category.assoc, hT, Category.assoc, πs, Category.assoc]
  · have ha : vT ≫ G.a = G'.a ≫ vP := by
      change vT ≫ (i.imageι ≫ pullback.fst p q) = (i'.imageι ≫ pullback.fst p' q') ≫ vP
      rw [← Category.assoc, hT, Category.assoc, πf, Category.assoc]
    have outer := IsPullback.paste_horiz G'.leftSquare.flip hj
    rw [Category.id_comp, ← ha, ← Category.comp_id vX] at outer
    exact IsPullback.of_right outer hw G.leftSquare.flip

end WeilConjectures.Etale
end

end
