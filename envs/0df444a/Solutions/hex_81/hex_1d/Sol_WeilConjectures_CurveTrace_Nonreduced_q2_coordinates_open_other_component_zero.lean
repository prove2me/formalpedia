-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_coordinates_open_other_component_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:28.025995+00:00
-- url     : https://prove2.me/submissions/db3cfb18-4c88-4dd8-90fc-3fe2d8b990f8

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap
import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Theorems.hex_05.hex_6b.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_range_comp_reduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_coordinates_open_other_component_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.HigherDirectImage.Curve (H2muEquivZMod)

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackCoeff_zero_of_zero_source
    {X Y : Scheme.{0}} (f : X ⟶ Y) {A B : SmallEtaleAbelianSheaf Y}
    {G : SmallEtaleAbelianSheaf X} (a : A ⟶ B)
    (β : B ⟶ (smallEtalePushforward f).obj G)
    (hzero : IsZero ((smallEtalePullback f).obj A)) (q : ℕ) (x : A.H q) :
    pullbackCoeff f β q (Sheaf.H.map a q x) = 0 := by
  let adj := adjG f
  let P := smallEtalePushforward f
  let L := smallEtalePullback f
  let ψ := L.map a ≫ flat f β
  have hβ : adj.unit.app B ≫ P.map (flat f β) = β :=
    (adj.homEquiv_unit _ _ (flat f β)).symm.trans ((adj.homEquiv _ _).apply_symm_apply β)
  have h : a ≫ β = adj.unit.app A ≫ P.map ψ := by
    have heta : a ≫ adj.unit.app B = adj.unit.app A ≫ P.map (L.map a) := adj.unit.naturality a
    rw [← hβ, ← Category.assoc, heta, Category.assoc, ← P.map_comp]
  have hx : pullbackCoeff f (adj.unit.app A) q x = 0 :=
    (Sheaf.subsingleton_H_of_isZero hzero q).elim _ _
  exact (pullbackCoeff_naturality f a ψ (adj.unit.app A) β h q x).trans
    ((congrArg (fun y : (L.obj A).H q ↦ Sheaf.H.map ψ q y) hx).trans (map_zero _))

private theorem normalized_range_disjoint_component_open
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (N : NormalizedComponents j p) (i r : irreducibleComponents X) (h : i ≠ r)
    (U : X.Opens) (hSub : (U : Set X) ⊆ (i : Set X)) :
    Disjoint (Set.range (U.ι ≫ j)) (Set.range (N.map r ≫ reductionInclusion P)) := by
  rw [normalizedComponent_range_comp_reduction N r]
  let V : Set P := Set.range (U.ι ≫ j)
  have hV : IsOpen V := (U.ι ≫ j).isOpenEmbedding.isOpen_range
  have hη := (genericPoints.isGenericPoint_ofComponent r).image j.continuous
  refine Set.disjoint_left.mpr (fun x hx hx' ↦ ?_)
  have hmem : j r.property.1.genericPoint ∈ V :=
    (hη.mem_open_set_iff hV).mpr ⟨x,hx',hx⟩
  obtain ⟨y,hy⟩ := hmem
  have he : U.ι y = r.property.1.genericPoint :=
    j.isOpenEmbedding.injective (show j (U.ι y) = _ from hy)
  have hgen : r.property.1.genericPoint ∈ (i : Set X) := he ▸ hSub y.property
  have hri := (IsGenericPoint.mem_closed_set_iff (genericPoints.isGenericPoint_ofComponent r)
    (isClosed_of_mem_irreducibleComponents _ i.property)).mp hgen
  exact h (Subtype.ext ((r.property.2 i.property.1 hri).antisymm hri))

set_option backward.isDefEq.respectTransparency false in

/-- Classes supported in one component have zero coordinate on the other components -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}}
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ Spec (.of k)}
    {n : ℕ} [NeZero n] {hn : (n : k) ≠ 0}
    (D : Construction j p n hn) (i r : irreducibleComponents X) (hir : i ≠ r)
    (U : X.Opens) (hSub : (U : Set X) ⊆ (i : Set X))
    [IsIso (muRestriction U.ι n)] (z : HcTwo (U.ι ≫ j) n) :
    coordinates D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 z) r = 0 := by
  let w := U.ι ≫ j
  let a := D.normalized.map r
  let b := reductionInclusion P
  let A := (shriek w).obj (mu U.toScheme n)
  let B := (shriek j).obj (mu X n)
  let L := smallEtalePullback b
  let η := (adjG b).unit
  let opn := q2OpenSheafMap U.ι j n
  let V := reducedOpenMap j
  have : IsIso (muRestriction V n) := D.rootsIso
  let c := (shriekCartesianIso j b (reducedSourceMap j) V
    (IsPullback.of_hasPullback j b)).hom.app (mu X n)
  let m := (shriek V).map (muRestriction (reducedSourceMap j) n)
  let f := (shriek V).map ((asIso (muRestriction V n)).inv ≫
    ((restrIsoPullback V).app (mu (reduction P) n)).inv) ≫
      (shriekAdj V).counit.app (mu (reduction P) n)
  have hd : Disjoint (Set.range w) (Set.range (a ≫ b)) :=
    normalized_range_disjoint_component_open j p D.normalized i r hir U hSub
  have : IsEmpty ↥(pullback w (a ≫ b)) := ⟨fun x ↦ by
    have h := congrArg (fun g : pullback w (a ≫ b) ⟶ P ↦ g x) (pullback.condition (f := w))
    exact Set.disjoint_left.mp hd ⟨pullback.fst w (a ≫ b) x,rfl⟩
      ⟨pullback.snd w (a ≫ b) x,h.symm⟩⟩
  have hz : IsZero ((smallEtalePullback a).obj (L.obj A)) :=
    (isZero_pullback_shriek w (a ≫ b) (mu U.toScheme n)).of_iso
      ((smallEtalePullbackComp a b).app A).symm
  have hN : pullbackCoeff b (η.app B) 2 (Sheaf.H.map opn 2 z) =
      Sheaf.H.map (L.map opn) 2 (pullbackCoeff b (η.app A) 2 z) :=
    pullbackCoeff_naturality b opn (L.map opn) (η.app A) (η.app B) (η.naturality opn) 2 z
  have hz' := pullbackCoeff_zero_of_zero_source a (L.map opn ≫ c ≫ m ≫ f) (betaMu a n)
    hz 2 (pullbackCoeff b (η.app A) 2 z)
  change componentDegree D.normalized n hn r
    (Sheaf.H.map f 2 (Sheaf.H.map m 2 (Sheaf.H.map c 2
      (pullbackCoeff b (η.app B) 2 (Sheaf.H.map opn 2 z))))) = 0
  rw [hN]
  let z₀ : (L.obj A).H 2 := pullbackCoeff b (η.app A) 2 z
  have hCompose :
      Sheaf.H.map f 2 (Sheaf.H.map m 2 (Sheaf.H.map c 2 (Sheaf.H.map (L.map opn) 2 z₀))) =
        Sheaf.H.map (L.map opn ≫ c ≫ m ≫ f) 2 z₀ := by
    simp only [Sheaf.H.map_comp_apply]; rfl
  have hzDegree : componentDegree D.normalized n hn r
    (Sheaf.H.map (L.map opn ≫ c ≫ m ≫ f) 2 z₀) = 0 := by
    let Q := D.normalized.curve r
    let cQ := a ≫ b ≫ p
    have : IsIntegral Q := D.normalized.integral r
    have : IsProper cQ := D.normalized.proper r
    have : SmoothOfRelativeDimension 1 cQ := D.normalized.smooth r
    change H2muEquivZMod cQ n hn (pullbackCoeff a (betaMu a n) 2 _) = 0
    exact (congrArg (fun y : (mu Q n).H 2 ↦ H2muEquivZMod cQ n hn y) hz').trans (map_zero _)
  exact (congrArg (componentDegree D.normalized n hn r) hCompose).trans hzDegree

end WeilConjectures.CurveTrace.Nonreduced
end

end
