-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:33:29.955328+00:00
-- url     : https://prove2.me/submissions/6b92f185-6a3e-48ea-ae5f-44ff181a9b1c

import Mathlib
import Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
import Theorems.hex_e3.hex_6c.Thm_WeilConjectures_TraceFormula_Finiteness_descLcc_step

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)

attribute [instance] TrivData.finite TrivData.etale TrivData.integral TrivData.fin

variable [IsDomain A] [IsIntegrallyClosed A]

section LES

variable {Ω Ω' : Type}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  (q : ℕ)

end LES

section Main

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))

include hNF hRS K hn in

/-- Generic constancy of the higher direct images of an extension by zero -/
theorem _root_.solution (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme)
    (hL : IsFiniteLocallyConstant L) (hnL : n • 𝟙 L = 0) :
    AwayLcc ((shriek (jCompl i0)).obj L) := by
  have key : ∀ k, DescLcc i0 n (3 - k) := by
    intro k
    induction k with
    | zero => exact descLcc_three i0 n K hn
    | succ k ih =>
      by_cases hk : k < 3
      · have e : 3 - k = (3 - (k + 1)) + 1 := by omega
        rw [e] at ih
        exact descLcc_step i0 n hNF hRS K hn _ ih
      · have e : 3 - (k + 1) = 3 - k := by omega
        rw [e]
        exact ih
  obtain ⟨a, ha, h⟩ := key 3 L hL hnL
  exact ⟨a, ha, fun q ↦ h q (by omega)⟩

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
