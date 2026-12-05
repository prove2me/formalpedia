-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.cauchySC_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:06.317224+00:00
-- url     : https://prove2.me/submissions/54f34a17-7a8f-4ec5-8aa8-8dae3e5b283b

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.cauchySC_shortExact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek

set_option backward.isDefEq.respectTransparency.types false

section Coeff

/-- The short complex of an element of order ℓ is exact -/
theorem _root_.solution (M : Ab.{1}) (ℓ : ℕ) [NeZero ℓ] (x : ToType M)
    (hx : addOrderOf x = ℓ) :
    (cauchySC M ℓ x (by rw [← hx]; exact addOrderOf_nsmul_eq_zero x)).ShortExact := by
  have hx' : ℓ • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    intro y hy
    exact (QuotientAddGroup.eq_zero_iff (N := (zmodToAb M ℓ x hx').hom.range) y).1 hy
  · rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
    rintro ⟨k⟩ hk
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    change (zmodToAb M ℓ x hx').hom ⟨(k : ZMod ℓ)⟩ = 0 at hk
    rw [zmodToAb_apply M ℓ x hx' k, ← addOrderOf_dvd_iff_zsmul_eq_zero, hx] at hk
    exact ULift.ext _ _ ((ZMod.intCast_zmod_eq_zero_iff_dvd k ℓ).2 hk)
  · rw [AddCommGrpCat.epi_iff_surjective]
    exact QuotientAddGroup.mk'_surjective (zmodToAb M ℓ x hx').hom.range

variable (K : Type)
  [Field K]
  [PerfectField K]
  {A : Type}
  [CommRing A]
  [IsDomain A]
  [Algebra K A]
  [Algebra.FiniteType K A]
  {D0 : Scheme.{0}}
  (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)]
  [AlgebraicGeometry.Etale (i0 ≫ P1.π A)]
  {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme)
  [IsFinite p]
  [AlgebraicGeometry.Etale p]
  [AlgebraicGeometry.IsIntegral U']

end Coeff

end WeilConjectures.TraceFormula.Finiteness
end

end
