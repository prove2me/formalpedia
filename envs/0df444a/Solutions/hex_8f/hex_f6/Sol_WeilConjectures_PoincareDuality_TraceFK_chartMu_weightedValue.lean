-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartMu_weightedValue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:08.546568+00:00
-- url     : https://prove2.me/submissions/318df9e3-915a-4b71-95fe-41553c1342e8

import Mathlib
import Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Theorems.hex_41.hex_dd.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuPoint_component

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartMu_weightedValue`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

lemma stalkMap_naturality_general (t : FibPt f s) {G G' : SmallEtaleAbelianSheaf Y}
    (φ : G ⟶ G') :
    (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePushforward f).map φ) ≫
        stalkMap f s G' t =
      stalkMap f s G t ≫ (Scheme.pointSmallEtale t.1).sheafFiber.map φ := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun V x ↦ ?_)
  change (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫
      (Scheme.pointSmallEtale _).presheafFiber.map ((smallEtalePushforward _).map φ).hom ≫ _ =
    (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫ _ ≫
      (Scheme.pointSmallEtale t.1).presheafFiber.map φ.hom
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, toPresheafFiber_stalkMap,
    toPresheafFiber_stalkMap_assoc, GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

end WeilConjectures.TraceFormula.Noether
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.chartUnitValueHom from Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Noether (stalkMap_naturality_general)

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartUnitValueHom from Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted

private theorem chartUnitValue_sum {K I : Type} [Field K] [Fintype I]
    (w : I → ℕ) (z : I → ToType (unitsAb.obj (.of K))) :
    chartUnitValue (∑ i, w i • z i) = ∏ i, chartUnitValue (z i) ^ w i := by
  change chartUnitValueHom K (Multiplicative.ofAdd (∑ i, w i • z i)) = _
  rw [ofAdd_sum, map_prod]
  simp only [ofAdd_nsmul, map_pow] <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The weighted stalk trace on μ_n -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (n : ℕ)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj ((smallEtalePullback f).obj (mu Y n))))) :
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    chartUnitValue (chartMuPointEval s n (weightedStalkTrace f s (mu Y n) (fibreWeight f s) z)) =
      ∏ t : FibPt f s, chartUnitValue (chartMuPointEval t.val n
        (stalkMap f s (mu X n) t ((Scheme.pointSmallEtale s).sheafFiber.map
          ((smallEtalePushforward f).map (flat f (betaMu f n))) z))) ^ fibreWeight f s t := by
  let : Finite (FibPt f s) := fibPt_finite
  let : Fintype (FibPt f s) := Fintype.ofFinite _
  let pt := Scheme.pointSmallEtale s
  let G := (smallEtalePullback f).obj (mu Y n)
  let m := flat f (betaMu f n)
  let v := pt.sheafFiber.map ((smallEtalePushforward f).map m)
  let E := chartMuPointEval s n
  have h (t : FibPt f s) :
      traceComponent f s (mu Y n) t ≫ E =
        v ≫ stalkMap f s (mu X n) t ≫ chartMuPointEval t.val n := by
    change (stalkMap f s G t ≫ (componentIso f s (mu Y n) t).hom) ≫ E = _
    let b := stalkMap f s G t
    let a := (componentIso f s (mu Y n) t).hom
    let D := (Scheme.pointSmallEtale t.val).sheafFiber.map m
    let q := chartMuPointEval t.val n
    let p := stalkMap f s (mu X n) t
    calc
      (b ≫ a) ≫ E = b ≫ a ≫ E := Category.assoc b a E
      _ = b ≫ D ≫ q :=
        congrArg (fun k ↦ b ≫ k) (chartMuPoint_component f s t n)
      _ = (b ≫ D) ≫ q := (Category.assoc b D q).symm
      _ = (v ≫ p) ≫ q :=
        congrArg (fun k ↦ k ≫ q) (stalkMap_naturality_general f s t m).symm
      _ = v ≫ p ≫ q := Category.assoc v p q
  change chartUnitValue ((weightedStalkTrace f s (mu Y n) (fibreWeight f s) ≫ E) z) = _
  rw [weightedStalkTrace, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
  simp_rw [Preadditive.nsmul_comp, h]
  erw [AddCommGrpCat.sum_apply']
  simp only [AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply, ConcreteCategory.comp_apply]
  exact chartUnitValue_sum _ _

end WeilConjectures.PoincareDuality.TraceFK
end

end
