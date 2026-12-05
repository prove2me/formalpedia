-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.eq_genericPoint_of_locallyQuasiFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:37.2319+00:00
-- url     : https://prove2.me/submissions/82ca5bdf-a5aa-4e03-bcb5-bd7a709704b9

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.eq_genericPoint_of_locallyQuasiFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

namespace WeilConjectures.CurveTrace.Nonreduced

/-- For a locally quasi-finite map from an irreducible scheme, the generic point is alone in its fibre -/
theorem _root_.solution {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    [IrreducibleSpace X] (x : X) (h : f x = f (genericPoint X)) : x = genericPoint X := by
  have hd := f.isDiscrete_preimage_singleton (f (genericPoint X))
  haveI : DiscreteTopology (f ⁻¹' {f (genericPoint X)}) := isDiscrete_iff_discreteTopology.mp hd
  have hsp : genericPoint X ⤳ x := genericPoint_specializes x
  have hsub : (⟨genericPoint X, rfl⟩ : f ⁻¹' {f (genericPoint X)}) ⤳ ⟨x, h⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp hsp
  exact (congrArg Subtype.val hsub.eq).symm

end WeilConjectures.CurveTrace.Nonreduced

end
