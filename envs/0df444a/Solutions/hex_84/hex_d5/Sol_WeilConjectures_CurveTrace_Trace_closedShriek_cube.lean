-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriek_cube
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:28:39.242387+00:00
-- url     : https://prove2.me/submissions/4b7e60b0-233f-4557-9aa4-431dd9c9138f

import Mathlib
import Theorems.hex_e8.hex_d0.Thm_WeilConjectures_CurveTrace_ParallelComponents_Pasting_shriekCart_paste
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriek_cube`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable {Y Y' : Scheme.{0}}
  (g : Y' ⟶ Y)
  [IsFinite g]
  (σ : Y ⟶ Y)
  [IsIso σ]
  (σ' : Y' ⟶ Y')
  [IsIso σ']

end BaseChange

section ClosedR1Ab

theorem closedR1_shriekCart_congr {U X Y P : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {f f' : Y ⟶ X} {q q' : P ⟶ U} (j' : P ⟶ Y) [IsOpenImmersion j'] (ef : f = f') (eqq : q = q')
    (H : IsPullback q j' j f) (H' : IsPullback q' j' j f') (A : SmallEtaleAbelianSheaf U) :
    eqToHom (congrArg (fun d => (smallEtalePullback d).obj ((shriek j).obj A)) ef) ≫
        (ParallelComponents.Pasting.shriekCartesianIso j f' q' j' H').hom.app A =
      (ParallelComponents.Pasting.shriekCartesianIso j f q j' H).hom.app A ≫
        (shriek j').map (eqToHom (congrArg (fun d => (smallEtalePullback d).obj A) eqq)) := by
  subst ef eqq
  simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

set_option maxHeartbeats 400000 in

/-- A cube of base change isomorphisms for extension by zero -/
theorem _root_.solution (A : SmallEtaleAbelianSheaf Ub) :
    (smallEtalePullbackComp ib σ).inv.app ((shriek ι).obj A) ≫
        eqToHom (congrArg (fun d => (smallEtalePullback d).obj ((shriek ι).obj A)) Hib.w.symm) ≫
        (smallEtalePullbackComp σZ ib).hom.app ((shriek ι).obj A) ≫
        (smallEtalePullback σZ).map
          ((ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.app A) ≫
        (ParallelComponents.Pasting.shriekCartesianIso ιZ σZ FZ ιZ HιZ).hom.app
          ((smallEtalePullback ip).obj A) =
      (smallEtalePullback ib).map
          ((ParallelComponents.Pasting.shriekCartesianIso ι σ F ι Hι).hom.app A) ≫
        (ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.app
          ((smallEtalePullback F).obj A) ≫
        (shriek ιZ).map ((smallEtalePullbackComp ip F).inv.app A ≫
          eqToHom (congrArg (fun d => (smallEtalePullback d).obj A) H'.w.symm) ≫
          (smallEtalePullbackComp FZ ip).hom.app A) := by
  have p1 := ParallelComponents.Pasting.shriekCart_paste S1 HιZ A
  have p2 := ParallelComponents.Pasting.shriekCart_paste Hι S1 A
  have cg := closedR1_shriekCart_congr ι ιZ Hib.w.symm H'.w.symm (S1.paste_horiz Hι)
    (HιZ.paste_horiz S1) A
  have p1' : (smallEtalePullbackComp σZ ib).hom.app ((shriek ι).obj A) ≫
      (smallEtalePullback σZ).map
        ((ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.app A) ≫
      (ParallelComponents.Pasting.shriekCartesianIso ιZ σZ FZ ιZ HιZ).hom.app
        ((smallEtalePullback ip).obj A) =
      (ParallelComponents.Pasting.shriekCartesianIso ι (σZ ≫ ib) (FZ ≫ ip) ιZ
          (HιZ.paste_horiz S1)).hom.app A ≫
        (shriek ιZ).map ((smallEtalePullbackComp FZ ip).hom.app A) := by
    rw [p1]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
      Functor.comp_obj, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [p1', reassoc_of% cg, p2]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp]

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

end ClosedR1Ab

section ClosedR1Lambda

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]
  (F : Ub ⟶ Ub)
  (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ)
  (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F)

end ClosedR1Lambda

section Closed

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U Z : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (iZ : Z ⟶ U)
  [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
