-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.topologicalKrullDim_le_zero_of_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:10.553747+00:00
-- url     : https://prove2.me/submissions/00b1a8a4-2995-47cf-9508-fa3584434e5e

import Mathlib
import Theorems.hex_ae.hex_c2.Thm_WeilConjectures_Etale_CurveCd_mem_of_specializes_of_dense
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
# Solution of `WeilConjectures.Etale.CurveCd.topologicalKrullDim_le_zero_of_range`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

attribute [local instance] specializationOrder in

/-- The complement of a dense open in a scheme of dimension at most one has dimension zero -/
theorem _root_.solution {X Y : Scheme.{0}} [IsNoetherian X] (i : Y ⟶ X)
    [IsClosedImmersion i] (hdim : topologicalKrullDim X ≤ 1) {U : Set X} (hU : IsOpen U)
    (hd : Dense U) (hi : Set.range i.base = Uᶜ) : topologicalKrullDim Y ≤ 0 := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
    Order.krullDim_nonpos_iff_forall_isMax]
  intro a b hab
  by_contra h
  have hne : i.base a ≠ i.base b := fun e ↦ h (le_of_eq (i.isClosedEmbedding.injective e).symm)
  have hsp : i.base b ⤳ i.base a := (show b ⤳ a from hab).map i.continuous
  have hmem : i.base b ∈ Set.range i.base := ⟨b, rfl⟩
  rw [hi] at hmem
  exact hmem (mem_of_specializes_of_dense hdim hU hd hsp hne)

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
