-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.hcMap_transport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:29.299296+00:00
-- url     : https://prove2.me/submissions/109dc5e2-5831-4fbd-8aea-50f8fa9c7e00

import Mathlib
import Theorems.hex_a6.hex_9b.Thm_WeilConjectures_PoincareDuality_hcMap_transport_of_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.hcMap_transport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

/-- Compactly supported maps transported to a compactified neighbourhood -/
theorem _root_.solution {V V₁ W C D : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V) [IsOpenImmersion h₁] (iD : D ⟶ C)
    [IsClosedImmersion iD] (e : V₁ ⟶ (openCompl iD).toScheme) [IsIso e] (f : C ⟶ Xb) [IsFinite f]
    (hf : e ≫ jCompl iD ≫ f = h₁ ≫ j ≫ jCompl i) (h : W ⟶ V₁) [AlgebraicGeometry.Etale h]
    (ν r : ℕ) (H : hcMap iD (shriekGenMap ℓ e h ν) r = 0) :
    hcMap i (shriekGenMap ℓ (h₁ ≫ j) h ν) r = 0 :=
  hcMap_transport_of_finite ℓ i j h₁ iD e f hf h ν r H

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end
