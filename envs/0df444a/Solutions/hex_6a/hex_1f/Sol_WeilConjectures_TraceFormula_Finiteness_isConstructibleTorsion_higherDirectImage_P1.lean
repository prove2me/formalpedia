-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_higherDirectImage_P1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:39:54.316161+00:00
-- url     : https://prove2.me/submissions/36180298-0af2-4b45-8131-c99e78eba425

import Mathlib
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_77.hex_68.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy1
import Theorems.hex_9c.hex_7a.Thm_WeilConjectures_TraceFormula_Finiteness_genericStratumStep_higherDirectImage
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_higherDirectImage_P1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0)

include K hF hn hnF in

/-- Higher direct images of the projective line are constructible -/
theorem _root_.solution (q : ℕ) :
    IsConstructibleTorsion ((higherDirectImage (P1.π A) q).obj F) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨S, hS⟩ := exists_stratification_of_generic
    (genericStratumStep_higherDirectImage K hF n hn hnF q)
  exact isConstructibleTorsion_of_stratification S hS

end WeilConjectures.TraceFormula.Finiteness
end

end
