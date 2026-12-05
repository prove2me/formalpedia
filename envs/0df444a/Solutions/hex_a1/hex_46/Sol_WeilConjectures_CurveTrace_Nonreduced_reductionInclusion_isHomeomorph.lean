-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reductionInclusion_isHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:11.544164+00:00
-- url     : https://prove2.me/submissions/a79e7106-22c9-48a3-8ad9-af915052d92f

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reductionInclusion_isHomeomorph`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The reduction of a scheme is homeomorphic to it -/
theorem _root_.solution (P : Scheme.{0}) :
    IsHomeomorph (reductionInclusion P) := by
  have hsurj : Function.Surjective (reductionInclusion P) := by
    intro x
    change x ∈ Set.range P.nilradical.subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    trivial
  exact isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(reductionInclusion P).isClosedEmbedding.isEmbedding, hsurj⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
