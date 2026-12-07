-- Prove2me | solution 1 for WeilConjectures.exists_finset_adjoin_eq_top_of_essFiniteType
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:24.035153+00:00
-- url     : https://prove2.me/submissions/65c22af9-f603-4bfa-accd-249176a8b8e8

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Finsupp.SMul
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.exists_finset_adjoin_eq_top_of_essFiniteType`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures
attribute [local instance] MvPolynomial.gradedAlgebra

section FiniteGeneration

/-- A field essentially of finite type is finitely generated as a field -/
theorem _root_.solution {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra.EssFiniteType k F] :
    ∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤ := by
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := k) (S := F)
  refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((IsUnit.submonoid F).comap (algebraMap (Algebra.adjoin k (s : Set F)) F)) x
  have hle : ∀ y : Algebra.adjoin k (s : Set F),
      (y : F) ∈ IntermediateField.adjoin k (s : Set F) := fun y ↦
    IntermediateField.algebra_adjoin_le_adjoin k _ y.2
  have hb : algebraMap (Algebra.adjoin k (s : Set F)) F (b : Algebra.adjoin k (s : Set F)) ≠ 0 :=
    (b.2 : IsUnit _).ne_zero
  have hx : IsLocalization.mk' F a b = algebraMap _ F a /
      algebraMap _ F (b : Algebra.adjoin k (s : Set F)) := by
    rw [eq_div_iff hb, IsLocalization.mk'_spec]
  change IsLocalization.mk' F a b ∈ _
  rw [hx]
  exact div_mem (hle a) (hle b)

end FiniteGeneration

end WeilConjectures

end
