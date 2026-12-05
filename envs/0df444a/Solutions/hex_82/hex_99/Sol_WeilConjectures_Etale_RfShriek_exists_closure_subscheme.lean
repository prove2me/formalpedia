-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.exists_closure_subscheme
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:17.051175+00:00
-- url     : https://prove2.me/submissions/84c1ddfe-a0eb-4966-a0d0-0a9f4a164565

import Mathlib
import Theorems.hex_fd.hex_a5.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_closure_le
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
# Solution of `WeilConjectures.Etale.RfShriek.exists_closure_subscheme`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The closure of an open subscheme is a closed subscheme of the same dimension -/
theorem _root_.solution {K : Type} [Field K] {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ P) (_ : IsClosedImmersion ι),
      Set.range j.base ⊆ Set.range ι.base ∧ topologicalKrullDim Z ≤ topologicalKrullDim U := by
  let C : TopologicalSpace.Closeds P := ⟨closure (Set.range j.base), isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range I.subschemeι.base = closure (Set.range j.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, hr ▸ subset_closure, ?_⟩
  have e := (I.subschemeι.isClosedEmbedding.isEmbedding).toHomeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  have h := topologicalKrullDim_closure_le j g
  rw [← hr] at h
  exact h

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek
end

end
