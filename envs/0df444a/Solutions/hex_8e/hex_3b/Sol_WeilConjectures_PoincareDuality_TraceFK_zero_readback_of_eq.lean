-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.zero_readback_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:22.811952+00:00
-- url     : https://prove2.me/submissions/dafa30d9-1495-43e4-baf1-856394cdc3b4

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.zero_readback_of_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

section Generic

variable {C D : Type*} [Category C] [Category D]

/-- A diagram chase: a trace read after a natural transformation -/
theorem _root_.solution (H P₀ : C ⥤ D) (Z : H ⟶ P₀) {c d : C} (a : c ⟶ d) {T : D}
    (q : H.obj c ⟶ T) (r : H.obj d ⟶ T) (t : P₀.obj d ⟶ T) (g : P₀.obj c ⟶ T)
    (h₁ : q = H.map a ≫ r) (h₂ : r = Z.app d ≫ t) (hg : g = P₀.map a ≫ t) :
    q = Z.app c ≫ g := by
  subst h₁ h₂ hg
  exact Z.naturality_assoc a t

end Generic

end WeilConjectures.PoincareDuality.TraceFK
end

end
