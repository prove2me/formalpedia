-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.traceComponent_of_piece
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:00.908506+00:00
-- url     : https://prove2.me/submissions/ffd4e2af-a104-4a06-9a5b-9bd903282156

import Mathlib
import Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.traceComponent_of_piece`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
local notation "Z" => Functor.obj (smallEtaleBaseChange f) V
local notation "p" => pullback.fst V.hom f

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk components of a section agreeing with a unit image on a piece -/
theorem _root_.solution {P : X.Etale} (i : P ⟶ (Z))
    (a : ToType ((H).obj.obj (op V))) (b : ToType (F.obj.obj (op V)))
    (ha : (G).obj.map i.op a = (G).obj.map i.op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) b))
    {K : Type} [Field K] [IsAlgClosed K] (q : Spec (.of K) ⟶ V.left)
    (u : FibPt (i.left ≫ p) q) :
    let s := q ≫ V.hom
    let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
    let t := fibPtEquiv (IsPullback.of_hasPullback V.hom f).flip q (piecePoint p q i.left u)
    traceComponent f s F t (germ H x a) = germ F x b := by
  let s := q ≫ V.hom
  let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
  let t := fibPtEquiv (IsPullback.of_hasPullback V.hom f).flip q (piecePoint p q i.left u)
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  have h₁ : (u.val ≫ i.left) ≫ pullback.fst V.hom f = q :=
    (Category.assoc _ _ _).trans u.property
  have h₂ : (u.val ≫ i.left) ≫ pullback.snd V.hom f = t.val := rfl
  have hl : u.val ≫ i.left = (liftPt f s t x).left := by
    apply pullback.hom_ext
    · exact h₁.trans (fibLift_fst f s q rfl t).symm
    · exact h₂.trans (fibLift_snd f s q rfl t).symm
  have hw : u.val ≫ P.hom = t.val := by
    exact (congrArg (fun m ↦ u.val ≫ m) (MorphismProperty.Over.w i).symm).trans
      ((Category.assoc _ _ _).symm.trans h₂)
  let φ := Scheme.pointSmallEtale t.val
  let w : φ.fiber.obj P := Over.homMk u.val hw
  have hmap : φ.fiber.map i w = liftPt f s t x := Over.OverMorphism.ext hl
  have hg (z : ToType ((G).obj.obj (op (Z)))) :=
    (φ.toPresheafFiber_w_apply i w (G).obj z).trans
      (congrArg (fun k ↦ φ.toPresheafFiber (Z) k (G).obj z) hmap)
  have h := (hg a).symm.trans
    ((congrArg (fun z ↦ φ.toPresheafFiber P w (G).obj z) ha).trans
      (hg (η.hom.app (op V) b)))
  have hst := toPresheafFiber_stalkMap_apply f s G t V x a
  exact (congrArg (fun z ↦ (componentIso f s F t).hom z) (hst.trans h)).trans
    (component_germ_unit f s F V x t b)

end WeilConjectures.Etale.TraceFlat
end

end
