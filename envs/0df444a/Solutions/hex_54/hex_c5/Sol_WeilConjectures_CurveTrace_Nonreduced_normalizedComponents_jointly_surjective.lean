-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_jointly_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:57.050553+00:00
-- url     : https://prove2.me/submissions/2256b0e8-4b35-4a26-9484-f70e7a6677f1

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_jointly_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The normalized components jointly cover the reduction -/
theorem _root_.solution
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j) (y : reduction P) :
    ∃ i, ∃ z : N.curve i, N.map i z = y := by
  let R : Set P := ⋃ i, Set.range (N.map i ≫ reductionInclusion P)
  have hClosed : IsClosed R := isClosed_iUnion_of_finite fun i => by
    have : IsFinite (N.map i) := N.finite i
    have : IsFinite (N.map i ≫ reductionInclusion P) := inferInstance
    exact (N.map i ≫ reductionInclusion P).isClosedMap.isClosed_range
  have hr : Set.range j ⊆ R := by
    rintro _ ⟨x, rfl⟩
    let i : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    have hi : IsGenericPoint i.property.1.genericPoint (i : Set X) :=
      i.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ i.property)
    have h : IsGenericPoint (j i.property.1.genericPoint) (closure (j '' (i : Set X))) :=
      hi.image j.continuous
    have : IsIntegral (N.curve i) := N.integral i
    have hη : j i.property.1.genericPoint ∈ R :=
      Set.mem_iUnion.mpr ⟨i, genericPoint (N.curve i), N.generic_image i⟩
    have himage : closure (j '' (i : Set X)) ⊆ R := by
      rw [← h.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hη) hClosed
    exact himage (subset_closure ⟨x, mem_irreducibleComponent, rfl⟩)
  have hy : reductionInclusion P y ∈ R :=
    closure_minimal hr hClosed (hDense (reductionInclusion P y))
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hy
  exact ⟨i, z, (reductionInclusion_isHomeomorph P).injective
    (by simpa only [Scheme.Hom.comp_apply] using hz)⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
