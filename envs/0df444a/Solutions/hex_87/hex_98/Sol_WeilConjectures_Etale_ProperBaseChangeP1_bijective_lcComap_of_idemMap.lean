-- Prove2me | solution 1 for WeilConjectures.Etale.ProperBaseChangeP1.bijective_lcComap_of_idemMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:47.684084+00:00
-- url     : https://prove2.me/submissions/d1744cab-5a59-46c1-9ff9-0ab8d3e17cde

import Mathlib
import Definitions.hex_2f.hex_da.Def_WeilConjectures_Etale_ProperBaseChangeP1Idempotents
import Theorems.hex_eb.hex_48.Thm_WeilConjectures_Etale_ProperBaseChangeP1_bijective_locallyConstant_comap_of_clopens

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProperBaseChangeP1.bijective_lcComap_of_idemMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace WeilConjectures.Etale.ProperBaseChangeP1

universe u v

/-- Locally constant functions are determined by idempotents of global functions -/
theorem _root_.solution {S T : Scheme.{u}} [CompactSpace S] (g : S ⟶ T)
    (hg : Function.Bijective (idemMap g.appTop)) (M : Type v) :
    Function.Bijective (HenselPair.lcComap M g) := by
  refine bijective_locallyConstant_comap_of_clopens g.base.hom ?_ ?_ M
  · intro U V hU hV hUV
    obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_basicOpen_eq hU
    obtain ⟨e', he', rfl⟩ := exists_isIdempotentElem_basicOpen_eq hV
    have h1 : g.base ⁻¹' (T.basicOpen e : Set T) = g.base ⁻¹' (T.basicOpen e' : Set T) := hUV
    rw [preimage_basicOpen_top, preimage_basicOpen_top] at h1
    have h2 : g.appTop e = g.appTop e' :=
      eq_of_basicOpen_eq (he.map _) (he'.map _) (SetLike.coe_injective h1)
    have h3 : (⟨e, he⟩ : Idem Γ(T, ⊤)) = ⟨e', he'⟩ := hg.1 (Subtype.ext h2)
    rw [show e = e' from congrArg Subtype.val h3]
  · intro W hW
    obtain ⟨ε, hε, rfl⟩ := exists_isIdempotentElem_basicOpen_eq hW
    obtain ⟨⟨e, he⟩, hee⟩ := hg.2 ⟨ε, hε⟩
    refine ⟨T.basicOpen e, isClopen_basicOpen_of_isIdempotentElem he, ?_⟩
    change g.base ⁻¹' (T.basicOpen e : Set T) = _
    rw [preimage_basicOpen_top]
    rw [show g.appTop e = ε from congrArg Subtype.val hee]

end WeilConjectures.Etale.ProperBaseChangeP1
end

end
