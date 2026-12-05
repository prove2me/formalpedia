-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_stalk_isIso_of_single_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:56.113733+00:00
-- url     : https://prove2.me/submissions/aa5d9c6c-66d2-43d4-8399-bec07f519584

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace
import Definitions.hex_d5.hex_f9.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy2
import Theorems.hex_fc.hex_01.Thm_WeilConjectures_Etale_TraceFlat_unit_traceComponent
import Theorems.hex_1b.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_unit
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_stalk_isIso_of_single_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open GrothendieckTopology
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Nonreduced

private theorem isIso_stalkMap_of_single_geometric_point
    {Y Z : Scheme.{0}} (f : Z ⟶ Y) [IsFinite f]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (G : SmallEtaleAbelianSheaf Z) (t : FibPt f s)
    (ht : ∀ v : FibPt f s, v = t) :
    IsIso (stalkMap f s G t) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let e := stalkEquiv (f := f) (s := s) G
  change Function.Bijective (fun z ↦ e z t)
  refine (show Function.Bijective (fun z : (∀ v : FibPt f s,
      ToType ((Scheme.pointSmallEtale v.val).sheafFiber.obj G)) ↦ z t) from ?_).comp
    e.bijective
  constructor
  · intro x y h
    funext v
    cases ht v
    exact h
  · intro y
    exact ⟨fun v ↦ (ht v).symm ▸ y, by simp⟩

private theorem isZero_finite_push_stalk_of_empty
    {Y Z : Scheme.{0}} (f : Z ⟶ Y) [IsFinite f]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (G : SmallEtaleAbelianSheaf Z) (h : IsEmpty (FibPt f s)) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((smallEtalePushforward f).obj G)) := by
  let e := stalkEquiv (f := f) (s := s) G
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun x y =>
    e.injective (funext (fun t => h.elim t))⟩

private theorem isIso_map_biproduct_lift_fintype
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasFiniteBiproducts C] (A : C ⥤ D) [A.Additive]
    {J : Type*} [Fintype J] {F : C} {G : J → C} (β : ∀ j, F ⟶ G j)
    (i : J) (hz : ∀ j, j ≠ i → IsZero (A.obj (G j)))
    (hi : IsIso (A.map (β i))) : IsIso (A.map (biproduct.lift β)) := by
  classical
  have hπ (j : J) (hj : j ≠ i) : A.map (biproduct.π G j) = 0 :=
    (hz j hj).eq_of_tgt _ _
  have htot : A.map (biproduct.π G i) ≫ A.map (biproduct.ι G i) = 𝟙 _ := by
    have h := congrArg A.map (IsBilimit.total (biproduct.isBilimit G))
    rw [A.map_sum, A.map_id, Finset.sum_eq_single i (fun j _ hj => by
      rw [A.map_comp, hπ j hj, zero_comp]) (by simp), A.map_comp] at h
    exact h
  have hcoord : A.map (biproduct.lift β) =
      A.map (β i) ≫ A.map (biproduct.ι G i) := by
    calc
      A.map (biproduct.lift β) = A.map (biproduct.lift β) ≫
          (A.map (biproduct.π G i) ≫ A.map (biproduct.ι G i)) := by rw [htot, Category.comp_id]
      _ = A.map (β i) ≫ A.map (biproduct.ι G i) := by
        rw [← Category.assoc, ← A.map_comp, biproduct.lift_π]
  refine ⟨⟨A.map (biproduct.π G i) ≫ inv (A.map (β i)), ?_, ?_⟩⟩
  · rw [← Category.assoc, ← A.map_comp, biproduct.lift_π, IsIso.hom_inv_id]
  · rw [hcoord, Category.assoc, IsIso.inv_hom_id_assoc, htot]

/-- The comparison with the normalized components is an isomorphism on the stalk at a point with a single lift -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ reduction P)
    (i : irreducibleComponents X) (t : FibPt (N.map i) s)
    (ht : ∀ v : FibPt (N.map i) s, v = t)
    (hz : ∀ r, r ≠ i → IsEmpty (FibPt (N.map r) s)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}).map
      (biproduct.lift (fun r => betaMu (N.map r) n))) := by
  let A := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let _ : A.Additive := Functor.additive_of_preserves_binary_products A
  have h0 (r : irreducibleComponents X) (hr : r ≠ i) :
      IsZero (A.obj ((smallEtalePushforward (N.map r)).obj (mu (N.curve r) n))) := by
    have : IsFinite (N.map r) := N.finite r
    exact isZero_finite_push_stalk_of_empty (N.map r) s _ (hz r hr)
  have h1 : IsIso (A.map (betaMu (N.map i) n)) := by
    have : IsFinite (N.map i) := N.finite i
    let f := N.map i
    let F := mu (reduction P) n
    let G := mu (N.curve i) n
    let η := (adjG f).unit.app F
    have hη : IsIso (A.map η) := by
      have : IsIso (stalkMap f s ((smallEtalePullback f).obj F) t) :=
        isIso_stalkMap_of_single_geometric_point f s _ t ht
      have h := TraceFlat.unit_traceComponent f s F t
      have hcomp : IsIso (A.map η ≫ TraceFlat.traceComponent f s F t) := by
        rw [h]
        infer_instance
      have : IsIso (TraceFlat.traceComponent f s F t) := by
        unfold TraceFlat.traceComponent
        infer_instance
      exact IsIso.of_isIso_comp_right (A.map η) (TraceFlat.traceComponent f s F t)
    let v := flat f (betaMu f n)
    have : IsIso v := muRestriction_isIso f (reductionInclusion P ≫ p) n hn
    have hβ : η ≫ (smallEtalePushforward f).map v = betaMu f n :=
      WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_unit f n
    rw [← hβ, Functor.map_comp]
    infer_instance
  exact isIso_map_biproduct_lift_fintype A _ i h0 h1

end WeilConjectures.CurveTrace.Nonreduced
end

end
