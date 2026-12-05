-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.component_opens_disjoint_dense
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:27.951493+00:00
-- url     : https://prove2.me/submissions/a4864b27-f445-40df-a1ad-ff20dd47f7eb

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.component_opens_disjoint_dense`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Nonempty opens inside distinct irreducible components are disjoint and their union is dense -/
theorem _root_.solution {X : Scheme.{0}}
    (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X)) :
    Pairwise (fun i j => Disjoint (U i : Set X) (U j : Set X)) ∧
      Dense (⋃ i, (U i : Set X)) := by
  have hGeneric (i : irreducibleComponents X) :
      i.property.1.genericPoint ∈ U i := by
    obtain ⟨x, hx⟩ := hU i
    exact IsGenericPoint.mem_open_set_iff (genericPoints.isGenericPoint_ofComponent i) (U i).isOpen |>.mpr
      ⟨x, hSub i hx, hx⟩
  refine ⟨?_, ?_⟩
  · intro i j hne
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hi : i.property.1.genericPoint ∈ U j :=
      (IsGenericPoint.mem_open_set_iff (genericPoints.isGenericPoint_ofComponent i) (U j).isOpen).mpr
        ⟨x, hSub i hxi, hxj⟩
    have hIncluded : (i : Set X) ⊆ (j : Set X) :=
      (IsGenericPoint.mem_closed_set_iff (genericPoints.isGenericPoint_ofComponent i)
        (isClosed_of_mem_irreducibleComponents _ j.property)).mp (hSub j hi)
    exact hne (Subtype.ext (hIncluded.antisymm (i.property.2 j.property.1 hIncluded)))
  · intro x
    let i : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    have hx : x ∈ (i : Set X) := mem_irreducibleComponent
    rw [← (genericPoints.isGenericPoint_ofComponent i).def] at hx
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i, hGeneric i⟩)) hx

end WeilConjectures.CurveTrace.Nonreduced
end

end
