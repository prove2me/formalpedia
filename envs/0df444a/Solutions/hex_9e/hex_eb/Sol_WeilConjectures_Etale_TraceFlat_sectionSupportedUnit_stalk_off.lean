-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.sectionSupportedUnit_stalk_off
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:10.622686+00:00
-- url     : https://prove2.me/submissions/d85bbffe-280b-4cc4-8c94-b6be7818bb87

import Mathlib
import Definitions.hex_f2.hex_d3.Def_WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.sectionSupportedUnit_stalk_off`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The section-supported unit vanishes at fibre points off the section -/
theorem _root_.solution {K : Type} [Field K] [IsSepClosed K]
    (s : Spec (.of K) ⟶ V) (t : FibPt p s) (ht : t.val default ∉ Set.range d)
    (G : SmallEtaleAbelianSheaf C) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((sectionSupportedUnit d p b a hd ha).app G) ≫
      stalkMap p s ((smallEtalePullback b).obj G) t = 0 := by
  let H := (smallEtalePullback b).obj G
  let F := (shriek d).obj ((restr d).obj H)
  let x : (smallEtalePullback a).obj G ⟶ (smallEtalePushforward p).obj F :=
    (sectionPushIso d p hd).inv.app _ ≫ (smallEtalePushforward p).map
      ((smallEtalePushforward d).map ((sectionRestrIso d b a ha).hom.app G) ≫
        (ShriekFin.clopenIso d).inv.app ((restr d).obj H))
  let ε := (shriekAdj d).counit.app H
  have h : (sectionSupportedUnit d p b a hd ha).app G =
      x ≫ (smallEtalePushforward p).map ε := by
    rw [sectionSupportedUnit_app, Category.assoc, ← Functor.map_comp]
    exact congrArg (fun m ↦ (sectionPushIso d p hd).inv.app ((smallEtalePullback a).obj G) ≫
      (smallEtalePushforward p).map m) (Category.assoc _ _ _).symm
  rw [h, Functor.map_comp, Category.assoc]
  erw [CurveTrace.finiteStalkMap_naturality p s ε t]
  have hz := isZero_shriekStalkOffOpen d t.val ht ((restr d).obj H)
  have hε : (Scheme.pointSmallEtale t.val).sheafFiber.map ε = 0 := hz.eq_of_src _ _
  erw [hε]
  simp only [comp_zero]

end WeilConjectures.Etale.TraceFlat
end

end
