-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.RadicialData.injective_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:41:43.164586+00:00
-- url     : https://prove2.me/submissions/147015c2-a52f-447e-8dbf-ddfa87984481

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.RadicialData.injective_algebraMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

namespace RadicialData

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {a : A}
  (R : RadicialData K A a)

set_option backward.isDefEq.respectTransparency.types false

section Domain

variable [IsDomain A]

/-- A radicial extension of a nonzero localization is injective -/
theorem _root_.solution (ha : a ≠ 0) :
    Function.Injective (algebraMap (Localization.Away a) R.A') := by
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, hq⟩ := R.surjective.surj ⟨⊥, Ideal.isPrime_bot⟩
  have : x ∈ (PrimeSpectrum.comap (algebraMap (Localization.Away a) R.A') q).asIdeal := by
    change algebraMap _ _ x ∈ q.asIdeal
    rw [hx]; exact zero_mem _
  have hq' : PrimeSpectrum.comap (algebraMap (Localization.Away a) R.A') q = ⟨⊥, Ideal.isPrime_bot⟩ :=
    hq
  rw [hq'] at this
  exact this

end Domain

end RadicialData

end WeilConjectures.TraceFormula.Finiteness
end

end
