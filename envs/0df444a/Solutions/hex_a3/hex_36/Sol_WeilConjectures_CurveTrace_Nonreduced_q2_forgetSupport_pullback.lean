-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:29.97166+00:00
-- url     : https://prove2.me/submissions/1cae9195-62e5-4b5b-b068-46683c858dcf

import Mathlib
import Definitions.hex_d4.hex_f2.Def_WeilConjectures_CurveTrace_Nonreduced_Q2CompactPullback
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Theorems.hex_4f.hex_44.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_square

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)

open WeilConjectures.Etale.TraceFlat (restrCartesianMate restrCartesianMate_eq_sqPullIso shriekCartesian_counit)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback

private def openRestrictionIso {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (n : ℕ) [IsIso (muRestriction j n)] : (restr j).obj (mu P n) ≅ mu U n where
  hom := (restrIsoPullback j).hom.app (mu P n) ≫ muRestriction j n
  inv := (asIso (muRestriction j n)).inv ≫ (restrIsoPullback j).inv.app (mu P n)
  hom_inv_id := by
    simp only [Category.assoc, asIso_inv, IsIso.hom_inv_id_assoc, Iso.hom_inv_id_app]
  inv_hom_id := by
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, asIso_inv, IsIso.inv_hom_id]

private def kummerForgetSheafMap {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (n : ℕ) [IsIso (muRestriction j n)] : (shriek j).obj (mu U n) ⟶ mu P n :=
  (shriek j).map (openRestrictionIso j n).inv ≫ (shriekAdj j).counit.app (mu P n)

private theorem map_inverse_comp
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} (r : X ⟶ Y) (ri : Y ⟶ X) (b : Z ⟶ Y)
    (hInv : ri ≫ r = 𝟙 Y) :
    F.map (b ≫ ri) ≫ F.map r = F.map b := by
  rw [← F.map_comp, Category.assoc, hInv, Category.comp_id]

private theorem inverse_square_of_comparison
    {C : Type*} [Category C]
    {X Y A B D E S T : C}
    (x : X ⟶ A) (c : A ⟶ B) (r : B ⟶ D)
    (l : A ⟶ Y) (γ : Y ⟶ E) (t : B ⟶ E) (s : E ⟶ S) (b : S ⟶ T)
    (d : D ⟶ S) (f : X ⟶ T) (e : D ≅ T)
    (a : Y ⟶ X) (ai : X ⟶ Y) (hInv : ai ≫ a = 𝟙 X)
    (hMate : c ≫ t = l ≫ γ) (hNat : r ≫ d = t ≫ s)
    (hE : e.hom = d ≫ b) (hComp : x ≫ l = ai)
    (hSq : γ ≫ s ≫ b = a ≫ f) :
    x ≫ c ≫ r = f ≫ e.inv := by
  apply (cancel_mono e.hom).mp
  calc
    _ = x ≫ c ≫ r ≫ d ≫ b := by rw [hE]; simp only [Category.assoc]
    _ = x ≫ l ≫ γ ≫ s ≫ b := by rw [reassoc_of% hNat, reassoc_of% hMate]
    _ = ai ≫ γ ≫ s ≫ b := by rw [reassoc_of% hComp]
    _ = f := by rw [hSq, reassoc_of% hInv]
    _ = _ := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]

section
variable {U P U' P' : Scheme.{0}}
  (j : U ⟶ P) [IsOpenImmersion j] (i : P' ⟶ P) (u : U' ⟶ U)
  (j' : U' ⟶ P') [IsOpenImmersion j'] (h : IsPullback u j' j i)
  (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
private theorem cartesian_mate_component :
    (restrCartesianMate j i u j' h).app (mu P n) ≫
      (restrIsoPullback j').hom.app ((PB i).obj (mu P n)) =
    (PB u).map ((restrIsoPullback j).hom.app (mu P n)) ≫
      (sqPullIso j i j' u h.w.symm).hom.app (mu P n) :=
  restrCartesianMate_eq_sqPullIso j i u j' h (mu P n)

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_naturality_component :
    (restr j').map (muRestriction i n) ≫ (restrIsoPullback j').hom.app (mu P' n) =
      (restrIsoPullback j').hom.app ((PB i).obj (mu P n)) ≫ (PB j').map (muRestriction i n) :=
  (restrIsoPullback j').hom.naturality (muRestriction i n)

set_option backward.isDefEq.respectTransparency false in
private theorem open_restriction_inverse_component [IsIso (muRestriction j n)] :
    (PB u).map (openRestrictionIso j n).inv ≫ (PB u).map ((restrIsoPullback j).hom.app (mu P n)) =
      (PB u).map (asIso (muRestriction j n)).inv :=
  map_inverse_comp (PB u) ((restrIsoPullback j).hom.app (mu P n))
    ((restrIsoPullback j).inv.app (mu P n)) (asIso (muRestriction j n)).inv
    (Iso.inv_hom_id_app (restrIsoPullback j) (mu P n))

set_option backward.isDefEq.respectTransparency false in
omit [IsOpenImmersion j] in

private theorem pullback_inverse_cancel [IsIso (muRestriction j n)] :
    (PB u).map (asIso (muRestriction j n)).inv ≫ (PB u).map (muRestriction j n) =
      𝟙 ((PB u).obj (mu U n)) :=
  ((PB u).map_comp (asIso (muRestriction j n)).inv (muRestriction j n)).symm.trans
    ((congrArg (PB u).map (asIso (muRestriction j n)).inv_hom_id).trans ((PB u).map_id (mu U n)))

set_option backward.isDefEq.respectTransparency false in
omit [IsOpenImmersion j] [IsOpenImmersion j'] in
private theorem square_component {k : Type} [Field k] [IsAlgClosed k]
    (p : P ⟶ Spec (.of k)) [NeZero n] (hn : (n : k) ≠ 0) :
    (sqPullIso j i j' u h.w.symm).hom.app (mu P n) ≫
      (PB j').map (muRestriction i n) ≫ muRestriction j' n =
      (PB u).map (muRestriction j n) ≫ muRestriction u n :=
  q2_muRestriction_square j i u j' h.w.symm p n hn

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_inverse_square {k : Type} [Field k] [IsAlgClosed k]
    (p : P ⟶ Spec (.of k)) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction j' n)] :
    (PB u).map (openRestrictionIso j n).inv ≫
        (restrCartesianMate j i u j' h).app (mu P n) ≫
        (restr j').map (muRestriction i n) =
      muRestriction u n ≫ (openRestrictionIso j' n).inv :=
  inverse_square_of_comparison ((PB u).map (openRestrictionIso j n).inv)
    ((restrCartesianMate j i u j' h).app (mu P n)) ((restr j').map (muRestriction i n))
    ((PB u).map ((restrIsoPullback j).hom.app (mu P n)))
    ((sqPullIso j i j' u h.w.symm).hom.app (mu P n))
    ((restrIsoPullback j').hom.app ((PB i).obj (mu P n)))
    ((PB j').map (muRestriction i n)) (muRestriction j' n)
    ((restrIsoPullback j').hom.app (mu P' n))
    (muRestriction u n) (openRestrictionIso j' n)
    ((PB u).map (muRestriction j n)) ((PB u).map (asIso (muRestriction j n)).inv)
    (pullback_inverse_cancel j u n) (cartesian_mate_component j i u j' h n)
    (restriction_naturality_component i j' n) rfl
    (open_restriction_inverse_component j u n) (square_component j i u j' h n p hn)

end

set_option backward.isDefEq.respectTransparency false in

private theorem kummerForget_baseChange {k : Type} [Field k] [IsAlgClosed k]
    {U P U' P' : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (i : P' ⟶ P) (u : U' ⟶ U)
    (j' : U' ⟶ P') [IsOpenImmersion j'] (h : IsPullback u j' j i)
    (p : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction j' n)] :
    (PB i).map (kummerForgetSheafMap j n) ≫ muRestriction i n =
      (shriekCartesianIso j i u j' h).hom.app (mu U n) ≫
        (shriek j').map (muRestriction u n) ≫ kummerForgetSheafMap j' n := by
  let G := mu P n
  let G' := mu P' n
  let L := shriek j
  let J := shriek j'
  let I := PB i
  let W := PB u
  let r := muRestriction i n
  let α := (openRestrictionIso j n).inv
  let α' := (openRestrictionIso j' n).inv
  let C := (shriekCartesianIso j i u j' h).hom
  let β := (restrCartesianMate j i u j' h).app G
  let ε := (shriekAdj j).counit.app G
  let ε₀ := (shriekAdj j').counit.app (I.obj G)
  let ε' := (shriekAdj j').counit.app G'
  have hc : C.app ((restr j).obj G) ≫ J.map β ≫ ε₀ = I.map ε :=
    shriekCartesian_counit j i u j' h G
  have hnC : I.map (L.map α) ≫ C.app ((restr j).obj G) =
      C.app (mu U n) ≫ J.map (W.map α) := C.naturality α
  have he : ε₀ ≫ r = J.map ((restr j').map r) ≫ ε' :=
    ((shriekAdj j').counit.naturality r).symm
  have hu : W.map α ≫ β ≫ (restr j').map r = muRestriction u n ≫ α' :=
    restriction_inverse_square j i u j' h n p hn
  change I.map (L.map α ≫ ε) ≫ r =
    C.app (mu U n) ≫ J.map (muRestriction u n) ≫ J.map α' ≫ ε'
  rw [I.map_comp, Category.assoc, ← hc]
  simp only [Category.assoc]
  rw [reassoc_of% hnC, he, ← J.map_comp_assoc, ← J.map_comp_assoc,
    Category.assoc (W.map α), hu, J.map_comp_assoc]

set_option backward.isDefEq.respectTransparency false in

/-- Forgetting supports commutes with compact pullback along a cartesian square -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P X' P' : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (b : P' ⟶ P) (u : X' ⟶ X) (V : X' ⟶ P') [IsOpenImmersion V]
    (h : IsPullback u V j b) (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction V n)] (z : HcTwo j n) :
    pullbackCoeff b (betaMu b n) 2 (forgetSupport j n z) =
      forgetSupport V n (q2CompactPullback j b u V h n z) := by
  let F := (shriek j).obj (mu X n)
  let M := mu P n
  let η := (adjG b).unit
  let L := PB b
  let R := smallEtalePushforward b
  let f := kummerForgetSheafMap j n
  let g := kummerForgetSheafMap V n
  let c := (shriekCartesianIso j b u V h).hom.app (mu X n)
  let m := (shriek V).map (muRestriction u n)
  let β := betaMu b n
  let q := muRestriction b n
  have hβ : η.app M ≫ R.map q = β :=
    ((adjG b).homEquiv_unit _ _ q).symm.trans
      (((adjG b).homEquiv _ _).apply_symm_apply β)
  have hs : f ≫ β = η.app F ≫ R.map (L.map f ≫ q) := by
    have hη : f ≫ η.app M = η.app F ≫ R.map (L.map f) := η.naturality f
    rw [← hβ, ← Category.assoc, hη, Category.assoc, ← R.map_comp]
  have hc : L.map f ≫ q = c ≫ m ≫ g :=
    kummerForget_baseChange j b u V h p n hn
  let z' : (L.obj F).H 2 := pullbackCoeff b (η.app F) 2 z
  change pullbackCoeff b β 2 (Sheaf.H.map f 2 z) =
    Sheaf.H.map g 2 (Sheaf.H.map m 2 (Sheaf.H.map c 2 z'))
  calc
    _ = Sheaf.H.map (L.map f ≫ q) 2 z' :=
      pullbackCoeff_naturality b f (L.map f ≫ q) (η.app F) β hs 2 z
    _ = Sheaf.H.map (c ≫ m ≫ g) 2 z' :=
      congrArg (fun a ↦ Sheaf.H.map a 2 z') hc
    _ = _ := by simp only [Sheaf.H.map_comp_apply]; rfl

end WeilConjectures.CurveTrace.Nonreduced
end

end
