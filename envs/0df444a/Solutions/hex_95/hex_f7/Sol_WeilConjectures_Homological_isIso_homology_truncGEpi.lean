-- Prove2me | solution 1 for WeilConjectures.Homological.isIso_homology_truncGEpi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:01.880659+00:00
-- url     : https://prove2.me/submissions/023dd8c3-a0ba-4e09-8c18-d14a69d30437

import Mathlib
import Definitions.hex_eb.hex_99.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncation
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.isIso_homology_truncGEpi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (isIso_topEdge_truncation)

namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


/-- The truncation $K\to\tau_{\ge e}K$ is an isomorphism on $H^e$ -/
theorem _root_.solution (K : DerivedCategory.Plus A) (e : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor A e).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app K)) := by
  let T := DerivedCategory.Plus.TStructure.t (C := A)
  let B' := (T.truncLE (e - 1)).obj K
  have hB : B'.IsLE (e - 1) := inferInstanceAs (((T.truncLE (e - 1)).obj K).IsLE (e - 1))
  exact isIso_topEdge_truncation (𝟭 (DerivedCategory.Plus A)) K e e
    (DerivedCategory.Plus.isZero_homology_of_isLE B' (e - 1) e (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isLE B' (e - 1) (e + 1) (by omega))

variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
