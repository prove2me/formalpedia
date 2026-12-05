-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.isIso_sectionSupportedUnit_stalk_on
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:10.241877+00:00
-- url     : https://prove2.me/submissions/fd4c4000-88e0-46ca-bf93-64a4d7eee2ee

import Mathlib
import Definitions.hex_20.hex_29.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy3
import Definitions.hex_f2.hex_d3.Def_WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy
import Theorems.hex_7a.hex_f8.Thm_WeilConjectures_Etale_TraceFlat_isIso_shriekCounit_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.isIso_sectionSupportedUnit_stalk_on`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (hd : d ≫ p = 𝟙 V)

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The section-supported unit is an isomorphism at the graph point -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf C) :
    IsIso ((Scheme.pointSmallEtale u).sheafFiber.map ((sectionSupportedUnit d p b a hd ha).app G) ≫
      stalkMap p u ((smallEtalePullback b).obj G) (sectionGraphPoint u d p hd)) := by
  let H := (smallEtalePullback b).obj G
  let N := (restr d).obj H
  let M := (smallEtalePullback a).obj G
  let A := (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1})
  let t := sectionGraphPoint u d p hd
  let B := (Scheme.pointSmallEtale t.val).sheafFiber (A := Ab.{1})
  let m := (sectionRestrIso d b a ha).hom.app G
  let e := (ShriekFin.clopenIso d).inv.app N
  let ε := (shriekAdj d).counit.app H
  have h : A.map ((sectionSupportedUnit d p b a hd ha).app G) ≫ stalkMap p u H t =
      A.map ((sectionPushIso d p hd).inv.app M) ≫
        stalkMap p u ((smallEtalePushforward d).obj M) t ≫
        B.map ((smallEtalePushforward d).map m) ≫ B.map e ≫ B.map ε := by
    rw [sectionSupportedUnit_app]
    change A.map ((sectionPushIso d p hd).inv.app M ≫
      (smallEtalePushforward p).map ((smallEtalePushforward d).map m ≫ e ≫ ε)) ≫ _ = _
    let k : (smallEtalePushforward d).obj M ⟶ H := (smallEtalePushforward d).map m ≫ e ≫ ε
    change A.map ((sectionPushIso d p hd).inv.app M ≫ (smallEtalePushforward p).map k) ≫ _ = _
    rw [Functor.map_comp, Category.assoc]
    have hn : A.map ((smallEtalePushforward p).map k) ≫ stalkMap p u H t =
        stalkMap p u ((smallEtalePushforward d).obj M) t ≫ B.map k :=
      CurveTrace.finiteStalkMap_naturality p u k t
    refine (congrArg (fun z ↦ A.map ((sectionPushIso d p hd).inv.app M) ≫ z) hn).trans ?_
    simp only [k, Functor.map_comp, Category.assoc]
  have h₁ : IsIso (A.map ((sectionPushIso d p hd).inv.app M)) :=
    (A.mapIso ((sectionPushIso d p hd).app M).symm).isIso_hom
  have h₂ := isIso_sectionStalkMap u d p hd M
  have h₃ : IsIso (B.map ((smallEtalePushforward d).map m)) :=
    (B.mapIso ((smallEtalePushforward d).mapIso ((sectionRestrIso d b a ha).app G))).isIso_hom
  have h₄ : IsIso (B.map e) := (B.mapIso ((ShriekFin.clopenIso d).app N).symm).isIso_hom
  have h₅ : IsIso (B.map ε) := isIso_shriekCounit_stalk d u H
  exact h.symm ▸ IsIso.comp_isIso' h₁
    (IsIso.comp_isIso' h₂ (IsIso.comp_isIso' h₃ (IsIso.comp_isIso' h₄ h₅)))

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

variable (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat
end
end
end
end
end
end

end
