-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartForgetSupport_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:13.442154+00:00
-- url     : https://prove2.me/submissions/138ac6ab-5a44-454f-ac49-75898d4ca1f9

import Mathlib
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartForgetSupport_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Forgetting supports on constant sheaves -/
theorem _root_.solution {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) (A : Ab.{1}) :
    (shriek j).map (constIso (j ≫ p) A).inv ≫
        (forgetSupport j p).app (const Y A) ≫ (constIso p A).hom =
      (shriek j).map ((constIso j A).inv ≫ (restrIsoPullback j).inv.app (const P A)) ≫
        (shriekAdj j).counit.app (const P A) := by
  let L := shriek j
  let R := restr j
  let Q := smallEtalePullback j
  let F := const Y A
  let E := constIso p A
  let e := restrIsoPullback j
  let C := const P A
  let a := (constIso (j ≫ p) A).inv
  let b := (smallEtalePullbackComp j p).hom.app F
  let v := e.inv.app ((smallEtalePullback p).obj F)
  let t := (constIso j A).inv ≫ e.inv.app C
  let ε := (shriekAdj j).counit
  have hforget : (forgetSupport j p).app F = L.map (b ≫ v) ≫ ε.app ((smallEtalePullback p).obj F) := by
    simp only [forgetSupport, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Iso.trans_hom, Iso.symm_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
      Category.id_comp]
    rfl
  have hab : a ≫ b ≫ v = t ≫ R.map E.inv := by
    have h₁ : a ≫ b = (constIso j A).inv ≫ Q.map E.inv := constIso_comp_inv p j A
    have h₂ : Q.map E.inv ≫ v = e.inv.app C ≫ R.map E.inv := e.inv.naturality E.inv
    calc
      _ = (a ≫ b) ≫ v := (Category.assoc _ _ _).symm
      _ = ((constIso j A).inv ≫ Q.map E.inv) ≫ v := congrArg (· ≫ v) h₁
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg ((constIso j A).inv ≫ ·) h₂).trans (Category.assoc _ _ _).symm)
  have hc : ε.app ((smallEtalePullback p).obj F) ≫ E.hom =
      L.map (R.map E.hom) ≫ ε.app C :=
    (ε.naturality E.hom).symm
  have hd : (a ≫ b ≫ v) ≫ R.map E.hom = t := by
    rw [hab, Category.assoc, ← Functor.map_comp, E.inv_hom_id, R.map_id C, Category.comp_id]
  calc
    _ = L.map a ≫ L.map (b ≫ v) ≫ L.map (R.map E.hom) ≫ ε.app C := by
      rw [hforget, Category.assoc (L.map (b ≫ v)), hc]
    _ = L.map ((a ≫ b ≫ v) ≫ R.map E.hom) ≫ ε.app C := by
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    _ = _ := congrArg (fun q ↦ L.map q ≫ ε.app C) hd

end WeilConjectures.PoincareDuality.TraceFK
end

end
