-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_support
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:02:16.326719+00:00
-- url     : https://prove2.me/submissions/ac25037f-1c02-4891-ae1b-0092732e1a76

import Mathlib
import Definitions.hex_d2.hex_d3.Def_WeilConjectures_PoincareDuality_FundSuccOneNbhd
import Definitions.hex_19.hex_07.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy1
import Theorems.hex_57.hex_5a.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_isConstructible_of_specializes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_support`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace

namespace WeilConjectures.PoincareDuality.FundSuccOneNbhd

variable {S : Scheme.{0}}

theorem not_isZero_iff_of_addEquiv {A B : Ab.{1}} (e : ToType A ≃+ ToType B) :
    ¬ IsZero A ↔ ¬ IsZero B := by
  rw [AddCommGrpCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton,
    e.toEquiv.subsingleton_congr]

theorem support_specializes {G : SmallEtaleAbelianSheaf S} (hG : IsConstructibleTorsion G)
    (x : S) : ∃ O : Set S, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → (y ∈ support G ↔ x ∈ support G) := by
  obtain ⟨O, hO, hxO, hdata⟩ := Embed.exists_locData hG x
  refine ⟨O, hO, hxO, fun y hyO hxy ↦ ?_⟩
  obtain ⟨W, q, w₁, w₂, E, e, -, hw₁, -, -, hlift⟩ := hdata y hyO hxy
  obtain ⟨l, hl, -⟩ := hlift _ (geomPt S y) (geomPt_default S y)
  have ey : ToType ((sf (Scheme.pointSmallEtale (geomPt S y))).obj G) ≃+ ToType E := by
    rw [← hl]; exact stalkEquivOfLC q e l
  obtain ⟨E₀, -, h₀⟩ := Embed.exists_stalk_addEquiv hG x
  obtain ⟨ex⟩ := h₀ _ (geomPt S x) (geomPt_default S x)
  obtain ⟨ew⟩ := h₀ _ (geomPt W w₁ ≫ q) (by rw [Scheme.Hom.comp_apply, geomPt_default, hw₁])
  have ex' : ToType ((sf (Scheme.pointSmallEtale (geomPt S x))).obj G) ≃+ ToType E :=
    (ex.trans ew.symm).trans (stalkEquivOfLC q e (geomPt W w₁))
  change ¬ IsZero _ ↔ ¬ IsZero _
  rw [not_isZero_iff_of_addEquiv ey, not_isZero_iff_of_addEquiv ex']

/-- The support of a constructible sheaf is constructible -/
theorem _root_.solution [NoetherianSpace S] {M : SmallEtaleAbelianSheaf S}
    (hM : IsConstructibleTorsion M) : IsConstructible (support M) :=
  isConstructible_of_specializes _ (support_specializes hM)

end WeilConjectures.PoincareDuality.FundSuccOneNbhd
end

end
