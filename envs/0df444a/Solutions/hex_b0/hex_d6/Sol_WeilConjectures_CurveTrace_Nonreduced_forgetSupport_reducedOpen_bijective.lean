-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.forgetSupport_reducedOpen_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:49:56.898569+00:00
-- url     : https://prove2.me/submissions/721aace1-c49f-4959-a426-9eb0be210d25

import Mathlib
import Theorems.hex_4f.hex_35.Thm_WeilConjectures_CurveTrace_Nonreduced_forgetSupport_bijective_of_dense_open_curve
import Theorems.hex_f3.hex_70.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedCompactification_dim_dense

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.forgetSupport_reducedOpen_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Forgetting supports is bijective in degree two on the reduced model of a curve -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hdense : DenseRange j)
    (hCurve : (j ≫ p).HasRelativeDimension 1) (n : ℕ)
    [IsIso (muRestriction (reducedOpenMap j) n)] :
    Function.Bijective (forgetSupport (reducedOpenMap j) n) := by
  obtain ⟨hdim, hdenseRed⟩ := reducedCompactification_dim_dense j p hdense hCurve
  exact forgetSupport_bijective_of_dense_open_curve (reducedOpenMap j)
    (reductionInclusion P ≫ p) hdim hdenseRed n

end WeilConjectures.CurveTrace.Nonreduced
end

end
