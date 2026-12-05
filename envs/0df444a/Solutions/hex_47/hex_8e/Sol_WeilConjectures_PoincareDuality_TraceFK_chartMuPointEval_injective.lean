-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartMuPointEval_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:33.411088+00:00
-- url     : https://prove2.me/submissions/0ecd3ba2-aa43-460c-892f-78f1ec925223

import Mathlib
import Definitions.hex_8f.hex_f3.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartMuPointEval_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (constGerm bijective_constGerm cAdjX tP)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k K : Type} [Field k] [Field K] [IsSepClosed K] {Y : Scheme.{0}}
  (s : Spec (.of K) ⟶ Y)

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc]
theorem chartMuPointEval_germ (n : ℕ) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x (mu Y n).obj ≫ chartMuPointEval s n =
      (kernel.ι (n • 𝟙 (Gm Y))).hom.app (op V) ≫ chartGmPointApp s V x := by
  let pt := Scheme.pointSmallEtale s
  let i := kernel.ι (n • 𝟙 (Gm Y))
  change pt.toPresheafFiber V x (mu Y n).obj ≫
      pt.presheafFiber.map i.hom ≫ chartGmPointEval s = _
  rw [← Category.assoc, pt.toPresheafFiber_naturality, Category.assoc, chartGmPointEval_germ]

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartRootValue {n : ℕ} [NeZero n] (c : Y ⟶ Spec (.of k))
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) (a : ZN n) :
    let z := chartGmPointApp s V x (psiApp c n hζ V a)
    ((Additive.toMul z.down : Kˣ) : K) =
      Spec.preimage (s ≫ c) ((Additive.toMul (zetaHom n hζ a.down) : kˣ) : k) := by
  change chartPointRingEval x.left (Gm.unit Y (psiApp c n hζ V a)).val = _
  rw [Gm.unit_psiApp]
  exact chartPointRingEval_toGamma c s V x _

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartMuPointEval_constGerm {n : ℕ} [NeZero n]
    (c : Y ⟶ Spec (.of k)) {ζ : k} (hζ : IsPrimitiveRoot ζ n) (a : ZN n) :
    let V := termObj Y
    let u := (constantPresheafAdj Ab.{1} (termIsTerminal Y)).unit.app (ZN n)
    chartMuPointEval s n ((Scheme.pointSmallEtale s).sheafFiber.map (phi c n hζ)
      (constGerm s (ZN n) a)) =
      chartGmPointApp s V (tP s) (psiApp c n hζ V (u a)) := by
  dsimp only
  let pt := Scheme.pointSmallEtale s
  let V := termObj Y
  let u := (constantPresheafAdj Ab.{1} (termIsTerminal Y)).unit.app (ZN n)
  let P : (Y.Etale)ᵒᵖ ⥤ Ab.{1} := (Functor.const (Y.Etale)ᵒᵖ).obj (ZN n)
  have hunit : (cAdjX Y).unit.app (ZN n) =
      u ≫ (toSheafify (smallEtaleSiteTopology Y) P).app (op V) :=
    Adjunction.comp_unit_app _ _ (ZN n)
  let b := (cAdjX Y).unit.app (ZN n) a
  have hφ := pt.toPresheafFiber_naturality_apply (phi c n hζ).hom V (tP s) b
  have hi := ConcreteCategory.congr_hom (chartMuPointEval_germ s n V (tP s))
    ((phi c n hζ).hom.app (op V) b)
  have hι := ConcreteCategory.congr_hom
    (NatTrans.congr_app (phi_hom_comp_ι c n hζ) (op V)) b
  have hu := ConcreteCategory.congr_hom hunit a
  change chartMuPointEval s n
    (pt.presheafFiber.map (phi c n hζ).hom
      (pt.toPresheafFiber V (tP s) (constZN Y n).obj b)) = _
  refine (congrArg (fun z : ToType (pt.presheafFiber.obj (mu Y n).obj) ↦
    chartMuPointEval s n z) hφ).trans ?_
  refine hi.trans ?_
  refine (congrArg (fun z : ToType ((Gm Y).obj.obj (op V)) ↦
    chartGmPointApp s V (tP s) z) hι).trans ?_
  have hb : b = (toSheafify (smallEtaleSiteTopology Y) P).app (op V) (u a) := hu
  refine (congrArg (fun z : ToType ((constZN Y n).obj.obj (op V)) ↦
    chartGmPointApp s V (tP s) ((phiGm c n hζ).hom.app (op V) z)) hb).trans ?_
  exact congrArg (fun z : ToType ((Gm Y).obj.obj (op V)) ↦
    chartGmPointApp s V (tP s) z) (phiGm_app_toSheafify n c hζ V (u a))

set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation of μ_n at a point is injective -/
theorem _root_.solution {n : ℕ} [NeZero n] (c : Y ⟶ Spec (.of k))
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (chartMuPointEval s n) := by
  let pt := Scheme.pointSmallEtale s
  let V := termObj Y
  let u := (constantPresheafAdj Ab.{1} (termIsTerminal Y)).unit.app (ZN n)
  let m := pt.sheafFiber.map (phi c n hζ)
  let E := constGerm s (ZN n) ≫ m
  have hm : IsIso m := inferInstanceAs (IsIso (pt.sheafFiber.map (phi c n hζ)))
  have hE : Function.Surjective E :=
    ((ConcreteCategory.isIso_iff_bijective m).1 hm).2.comp
      (bijective_constGerm s (ZN n)).2
  intro v w hvw
  obtain ⟨a, rfl⟩ := hE v
  obtain ⟨b, rfl⟩ := hE w
  have ha := chartMuPointEval_constGerm s c hζ a
  have hb := chartMuPointEval_constGerm s c hζ b
  have he : chartGmPointApp s V (tP s) (psiApp c n hζ V (u a)) =
      chartGmPointApp s V (tP s) (psiApp c n hζ V (u b)) := ha.symm.trans (hvw.trans hb)
  have hv := congrArg (fun z : ToType (unitsAb.obj (.of K)) ↦
    ((Additive.toMul z.down : Kˣ) : K)) he
  have hval := (chartRootValue s c hζ V (tP s) (u a)).symm.trans
    (hv.trans (chartRootValue s c hζ V (tP s) (u b)))
  have hh := (Spec.preimage (s ≫ c)).hom.injective hval
  have hu : u a = u b := by
    apply ULift.ext
    apply zetaHom_injective n hζ
    apply Additive.toMul.injective
    exact Units.ext hh
  have hub : Function.Injective u :=
    ((ConcreteCategory.isIso_iff_bijective _).1 (inferInstanceAs (IsIso
      ((Functor.constCompEvaluationObj Ab.{1} (op V)).hom.app (ZN n))))).1
  rw [hub hu]

end WeilConjectures.PoincareDuality.TraceFK
end

end
