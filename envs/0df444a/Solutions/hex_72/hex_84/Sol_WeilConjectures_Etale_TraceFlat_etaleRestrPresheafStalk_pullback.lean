-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.etaleRestrPresheafStalk_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:55.618104+00:00
-- url     : https://prove2.me/submissions/6d3941d9-1a87-4b47-988a-d47e2590b9c3

import Mathlib
import Definitions.hex_bf.hex_55.Def_WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.etaleRestrPresheafStalk_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.etaleDiagonal_point WeilConjectures.Etale.TraceFlat.restrUnit_section from Definitions.hex_bf.hex_55.Def_WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat
open private etaleDiagonal_point restrUnit_section from Definitions.hex_bf.hex_55.Def_WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback

variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (u : Spec (.of K) ⟶ U)

set_option backward.isDefEq.respectTransparency.types false in

/-- The restriction stalk map is the pullback stalk isomorphism -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf X) :
    etaleRestrPresheafStalk j (u ≫ j) ⟨u, rfl⟩ F.obj ≫ (sheafFiberPullbackIso j u).hom.app F =
      (Scheme.pointSmallEtale u).sheafFiber.map ((restrIsoPullback j).hom.app F) := by
  let t := Scheme.pointSmallEtale u
  let s := Scheme.pointSmallEtale (u ≫ j)
  let α := (restrIsoPullback j).hom.app F
  let β := (sheafFiberPullbackIso j u).hom.app F
  let η := (smallEtalePullbackPushforwardAdjunction j).unit.app F
  let ηR := (restrAdj j).unit.app F
  let H := (smallEtalePullback j).obj F
  apply t.presheafFiber_hom_ext
  intro W x
  let m := (etaleMapAdj j).unit.app W
  let Y := (etaleMap j).obj W
  let y := etaleImageNeighbourhood j (u ≫ j) ⟨u, rfl⟩ W x
  have e₀ : ηR.hom.app (op Y) ≫ α.hom.app (op ((smallEtaleBaseChange j).obj Y)) =
      η.hom.app (op Y) := by
    have eq := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj j)
      (smallEtalePullbackPushforwardAdjunction j) F
    exact congrArg (fun k ↦ k.hom.app (op Y)) eq
  have e₁ : η.hom.app (op Y) ≫ H.obj.map m.op = α.hom.app (op W) := by
    let r := ηR.hom.app (op Y)
    let α₀ := α.hom.app (op ((smallEtaleBaseChange j).obj Y))
    let α₁ := α.hom.app (op W)
    let k := ((restr j).obj F).obj.map m.op
    let k' := H.obj.map m.op
    have hn : k ≫ α₁ = α₀ ≫ k' := α.hom.naturality m.op
    calc
      _ = (r ≫ α₀) ≫ k' := congrArg (fun v ↦ v ≫ k') e₀.symm
      _ = r ≫ α₀ ≫ k' := Category.assoc _ _ _
      _ = r ≫ k ≫ α₁ := congrArg (fun v ↦ r ≫ v) hn.symm
      _ = (r ≫ k) ≫ α₁ := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ α₁ := congrArg (fun v ↦ v ≫ α₁) (restrUnit_section j F W)
      _ = _ := Category.id_comp _
  have e₂ := t.toPresheafFiber_w m x H.obj
  change t.toPresheafFiber W x ((restr j).obj F).obj ≫ _ ≫ β =
    t.toPresheafFiber W x ((restr j).obj F).obj ≫ t.presheafFiber.map α.hom
  erw [← Category.assoc, etaleRestrPresheafStalk_germ j (u ≫ j) ⟨u, rfl⟩ F.obj W x,
    toPresheafFiber_sheafFiberPullbackIso_hom, t.toPresheafFiber_naturality]
  change η.hom.app (op Y) ≫ t.toPresheafFiber _ (fiberCompEquiv j u Y y) H.obj = _
  erw [← etaleDiagonal_point j u W x, ← e₂, ← Category.assoc, e₁]

end WeilConjectures.Etale.TraceFlat
end

end
