-- Prove2me | solution 1 for WeilConjectures.Etale.shriekBaseChangePlus_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:33.744692+00:00
-- url     : https://prove2.me/submissions/6da489fa-1d5b-475f-a42e-7ba71a16f776

import Mathlib
import Definitions.hex_4f.hex_25.Def_WeilConjectures_Etale_ShriekBaseChangePlusIdDefs
import Theorems.hex_d2.hex_20.Thm_WeilConjectures_Homological_derivedSquareIso_symm

attribute [local instance] WeilConjectures.Etale.o3bc5gaShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekBaseChangePlus_hom_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)


open WeilConjectures.Homological (plusSquareIso derivedSquareIso_symm)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

section Lecture

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The base change isomorphism of $j_!$ on $D^+$ is induced from sheaves -/
theorem _root_.solution {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    {i : P' ⟶ P} {u : U' ⟶ U} {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i) :
    (shriekBaseChangePlus h).hom = (plusSquareIso (shriekCartesianIso j i u j' h)).hom := by
  simp only [shriekBaseChangePlus, plusSquareIso, Iso.symm_hom, derivedSquareIso_symm]
  rfl

end Lecture

end WeilConjectures.Etale
end

end
