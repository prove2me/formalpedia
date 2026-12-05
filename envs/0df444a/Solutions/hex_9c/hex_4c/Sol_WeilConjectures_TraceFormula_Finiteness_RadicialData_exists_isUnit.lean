-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.RadicialData.exists_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:29.05512+00:00
-- url     : https://prove2.me/submissions/4561864c-23ab-4b93-872c-942809da7f49

import Mathlib
import Definitions.hex_8a.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessNormalRadLoc
import Theorems.hex_7c.hex_21.Thm_WeilConjectures_TraceFormula_Finiteness_RadicialData_injective_algebraMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.RadicialData.exists_isUnit`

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

/-- Inverting an element of a radicial extension from below -/
theorem _root_.solution (ha : a ≠ 0) (b : R.A') (hb : b ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ algebraMap A R.A' c ≠ 0 ∧
      IsUnit (algebraMap R.A' (Localization.Away (algebraMap A R.A' c)) b) := by
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have hne := Ideal.comap_ne_bot_of_integral_mem hb (Ideal.mem_span_singleton_self b)
    (Algebra.IsIntegral.isIntegral (R := Localization.Away a) b)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) d
  have hspec := IsLocalization.mk'_spec (Localization.Away a) x s
  have hs : IsUnit (algebraMap A R.A' (s : A)) := by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]; exact R.isUnit_algebraMap_a.pow n
  have hc : algebraMap A R.A' x = algebraMap (Localization.Away a) R.A'
      (IsLocalization.mk' (Localization.Away a) x s) * algebraMap A R.A' (s : A) := by
    rw [IsScalarTower.algebraMap_apply A (Localization.Away a) R.A' x,
      IsScalarTower.algebraMap_apply A (Localization.Away a) R.A' (s : A), ← map_mul, hspec]
  have hd' : algebraMap (Localization.Away a) R.A' (IsLocalization.mk' (Localization.Away a) x s)
      ≠ 0 := fun h ↦ hd0 (R.injective_algebraMap ha (by rw [h, map_zero]))
  have hc0 : algebraMap A R.A' x ≠ 0 := by
    rw [hc]; exact mul_ne_zero hd' hs.ne_zero
  refine ⟨x, fun h ↦ hc0 (by rw [h, map_zero]), hc0, ?_⟩
  have hdvd : b ∣ algebraMap A R.A' x := by
    rw [hc]
    exact Dvd.dvd.mul_right (Ideal.mem_span_singleton.mp hd) _
  exact isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit _)

end Domain

end RadicialData

end WeilConjectures.TraceFormula.Finiteness
end

end
