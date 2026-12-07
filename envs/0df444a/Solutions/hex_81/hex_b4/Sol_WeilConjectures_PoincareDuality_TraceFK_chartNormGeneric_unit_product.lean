-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormGeneric_unit_product
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:11.233223+00:00
-- url     : https://prove2.me/submissions/ea148627-41c7-4a69-b4f5-55ed3ab745c1

import Mathlib
import Definitions.hex_f7.hex_3d.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericCover
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare
import Definitions.hex_45.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericEval
import Theorems.hex_f1.hex_55.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormOver_components

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormGeneric_unit_product`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.liftCompInv WeilConjectures.PoincareDuality.TraceFK.liftCompInv_last WeilConjectures.PoincareDuality.TraceFK.liftCongr WeilConjectures.PoincareDuality.TraceFK.liftCongr_last from Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private liftCompInv liftCompInv_last liftCongr liftCongr_last from Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

@[reassoc] private theorem liftCompInv_last :
    (liftCompInv V v g).left ≫ pullback.snd V.hom (g ≫ v) =
        pullback.snd (pullback.snd V.hom v) g :=
  pullback.lift_snd _ _ _

@[reassoc] private theorem liftCongr_last {a b : X' ⟶ Y} (e : a = b) :
    (liftCongr V e).left ≫ pullback.snd V.hom a = pullback.snd V.hom b :=
  pullback.lift_snd _ _ _

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.chartNormSquareRestriction_pullback from Definitions.hex_26.hex_70.Def_WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartNormSquareRestriction_pullback from Definitions.hex_26.hex_70.Def_WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

set_option backward.isDefEq.respectTransparency.types false in
theorem chartNormSquareRestrictionIso_hom :
    (chartNormSquareRestrictionIso h V).hom = (chartNormSquareRestriction h V).left := by
  apply pullback.hom_ext
  · exact (IsPullback.isoPullback_hom_fst (chartNormSquareRestriction_pullback h V)).trans
      (pullback.lift_fst _ _ _).symm
  · exact (IsPullback.isoPullback_hom_snd (chartNormSquareRestriction_pullback h V)).trans
      (pullback.lift_snd _ _ _).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormSquare_affine_value {X Y X' Y' : Scheme.{0}}
    {f : X ⟶ Y} (g : X' ⟶ Y') {u : X' ⟶ X} {v : Y' ⟶ Y}
    (h : IsPullback u g f v) (w : u ≫ f = g ≫ v)
    [IsFinite g] [Flat g] [IsLocallyNoetherian Y'] (V : Y.Etale)
    [IsAffine ((smallEtaleBaseChange v).obj V).left]
    (z : ToType (((smallEtalePushforward f).obj
      ((smallEtalePushforward u).obj (Gm X'))).obj.obj (op V))) :
    let U := (smallEtaleBaseChange v).obj V
    let t := chartNormSquareRestrictionIso h V
    (Gm.unit Y' (U := U) ((chartNormGm g).hom.app (op U)
        ((chartNormSquareComparison w (Gm X')).hom.app (op V) z))).val =
      chartNormOver g U (t.hom.appTop (Gm.unit X' z).val) := by
  intro U t
  let a := chartNormSquareRestriction h V
  let s := (Gm X').obj.map a.op z
  have hc : (chartNormSquareComparison w (Gm X')).hom.app (op V) z = s :=
    ConcreteCategory.congr_hom (chartNormSquareComparison_named_app h V (Gm X') w) z
  have hg : (chartNormGm g).hom.app (op U) s = chartNormGmApp g U s :=
    ConcreteCategory.congr_hom (chartNormGm_app_of_isAffine g U) s
  have hu : (Gm.unit X' s).val = t.hom.appTop (Gm.unit X' z).val :=
    (Gm.unit_map X' a z).trans
      (congrArg (fun m ↦ m.appTop (Gm.unit X' z).val)
        (chartNormSquareRestrictionIso_hom h V).symm)
  exact (congrArg (fun x ↦ (Gm.unit Y' (U := U) ((chartNormGm g).hom.app (op U) x)).val) hc).trans
    ((congrArg (fun x ↦ (Gm.unit Y' (U := U) x).val) hg).trans
      ((chartNormGmApp_unit g U s).trans (congrArg (chartNormOver g U) hu)))

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f]
  [IsFinite (Spec.map (chartFunctionFieldMap f))]
  [Flat (Spec.map (chartFunctionFieldMap f))]

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGeneric_affine_value (V : Y.Etale)
    [IsAffine ((smallEtaleBaseChange (genericMap Y)).obj V).left]
    (z : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op V))) :
    let g := Spec.map (chartFunctionFieldMap f)
    let U := (smallEtaleBaseChange (genericMap Y)).obj V
    let w := chartNormSquareRestrictionIso (chartGenericMap_isPullback f) V
    (Gm.unit (Spec Y.functionField) (U := U) ((chartNormGeneric f).hom.app (op V) z)).val =
      chartNormOver g U (w.hom.appTop (Gm.unit (Spec X.functionField) z).val) := by
  intro g U w
  have he := congrArg (fun x ↦ (Gm.unit (Spec Y.functionField) (U := U) x).val)
    (chartNormGeneric_eval f V z)
  exact he.trans (chartNormSquare_affine_value g (chartGenericMap_isPullback f)
    (chart_genericMap_comm f) V z)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (d : ChartData Y)

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

set_option backward.isDefEq.respectTransparency.types false in

/-- The generic norm splits over the components of the preimage -/
theorem _root_.solution
    [IsFinite (Spec.map (chartFunctionFieldMap f))]
    [Flat (Spec.map (chartFunctionFieldMap f))]
    (z : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op d.obj))) :
    let : Fintype (_root_.ConnectedComponents (chartDivisorCover f d).left) := Fintype.ofFinite _
    Units.map d.ψ.toMonoidHom (Gm.unit (Spec Y.functionField)
      ((chartNormGeneric f).hom.app (op d.obj) z)) =
    ∏ i : _root_.ConnectedComponents (chartDivisorCover f d).left,
      (let D := chartDivisorCoverData f cX d i
       let : Algebra d.L D.L := (chartFractionMap D d (chartDivisorGenericMap f cX d i)).toAlgebra
       let s := (Gpush X).obj.map (chartDivisorCoverInclusion f cX d i).op z
       Units.map (Algebra.norm d.L) (Units.map D.ψ.toMonoidHom (Gm.unit (Spec X.functionField) s))) := by
  intro FI
  let g := Spec.map (chartFunctionFieldMap f)
  let V := (smallEtaleBaseChange (genericMap Y)).obj d.obj
  let h := chartGenericMap_isPullback f
  let w := chartNormSquareRestrictionIso h d.obj
  let a := (Gm.unit (Spec X.functionField) z).val
  let b := w.hom.appTop a
  let E := chartFibreIso d.hU d.φ d.hφ
  have hv : IsAffine V.left := IsAffine.of_isIso E.hom
  have : IsAffine V.left := hv
  let I := _root_.ConnectedComponents (chartDivisorCover f d).left
  let D := fun i : I ↦ chartDivisorCoverData f cX d i
  let C := fun i : I ↦ ((smallEtaleBaseChange (genericMap X)).obj (D i).obj).left
  let L := fun i : I ↦ (D i).L
  let J := fun i : I ↦ chartDivisorGenericInclusion f cX d i
  let T := fun i : I ↦ chartFractionSections (D i)
  apply Units.ext
  rw [Units.coe_prod]
  have hnorm := chartNormGeneric_affine_value f d.obj z
  refine (congrArg d.ψ hnorm).trans ?_
  have hc := chartNormOver_components g V (C := C) (L := L) J
    (chartDivisorGeneric_isColimit f cX d) (chartFractionSections d) T b
  refine hc.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  let D := chartDivisorCoverData f cX d i
  let e := chartDivisorCoverInclusion f cX d i
  let t := (smallEtaleBaseChange (genericMap X)).map e
  let : Algebra d.L D.L := (chartFractionMap D d (chartDivisorGenericMap f cX d i)).toAlgebra
  change Algebra.norm d.L (D.ψ ((t.left ≫ w.inv).appTop b)) =
    Algebra.norm d.L (D.ψ ((Gm.unit (Spec X.functionField) ((Gpush X).obj.map e.op z)).val))
  apply congrArg (fun x ↦ Algebra.norm d.L (D.ψ x))
  have ht : ((t.left ≫ w.inv).appTop b) = t.left.appTop a := by
    have hw : (t.left ≫ w.inv) ≫ w.hom = t.left :=
      (Category.assoc _ _ _).trans
        ((congrArg (t.left ≫ ·) w.inv_hom_id).trans (Category.comp_id _))
    have hh : w.hom.appTop ≫ (t.left ≫ w.inv).appTop = t.left.appTop :=
      (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop hw)
    exact ConcreteCategory.congr_hom hh a
  exact ht.trans (Gm.unit_map (Spec X.functionField) t z).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
