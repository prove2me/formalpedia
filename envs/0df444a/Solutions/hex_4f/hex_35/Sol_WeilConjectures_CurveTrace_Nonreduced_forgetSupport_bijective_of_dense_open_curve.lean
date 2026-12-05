-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_dense_open_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:48:35.580894+00:00
-- url     : https://prove2.me/submissions/5d9c8a1d-d13d-427d-b41d-4eb43ca39d08

import Mathlib
import Theorems.hex_cb.hex_81.Thm_WeilConjectures_Etale_CurveCd_isFinite_of_proper_dimZero
import Theorems.hex_7c.hex_5b.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_le_zero_of_range
import Theorems.hex_29.hex_89.Thm_WeilConjectures_CurveTrace_Nonreduced_forgetSupport_bijective_of_finite_boundary

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_dense_open_curve`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

open WeilConjectures.Etale.CurveCd

/-- Forgetting supports is bijective in degree two for a dense open subset of a proper curve -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (c : P ⟶ Spec (.of k)) [IsProper c]
    (hdim : topologicalKrullDim P ≤ 1) (hdense : DenseRange j)
    (n : ℕ) [IsIso (muRestriction j n)] :
    Function.Bijective (forgetSupport j n) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian c
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian P := {}
  let C : TopologicalSpace.Closeds P :=
    ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range I.subschemeι.base = (Set.range j.base)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hC : topologicalKrullDim I.subscheme ≤ 0 :=
    topologicalKrullDim_le_zero_of_range I.subschemeι hdim j.isOpenEmbedding.isOpen_range hdense hr
  have : IsFinite (I.subschemeι ≫ c) := isFinite_of_proper_dimZero _ hC
  exact forgetSupport_bijective_of_finite_boundary j I.subschemeι hr c n

end WeilConjectures.CurveTrace.Nonreduced
end

end
