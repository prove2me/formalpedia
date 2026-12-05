-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_H1_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:53:29.779991+00:00
-- url     : https://prove2.me/submissions/47e8de52-529c-40ad-af3c-f504530a2a53

import Mathlib
import Theorems.hex_0b.hex_f3.Thm_WeilConjectures_Etale_exists_res1_eq_of_isLimit
import Theorems.hex_2f.hex_b7.Thm_WeilConjectures_Etale_res1_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_H1_of_isLimit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- $H^1$ of a limit vanishes if classes die along the system -/
theorem _root_.solution {Y : Scheme.{u}} {I : Type u} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (ProLim.Ed E)} (hc : IsLimit c)
    (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left] [∀ i, CompactSpace (E.obj i).left]
    [∀ i, QuasiSeparatedSpace (E.obj i).left] (M : Ab.{u + 1}) [Finite M]
    (h : ∀ (j : I) (ξ : H1 (E.obj j).left M), ∃ (j' : I) (a : j' ⟶ j),
      res1 (E.map a).left M ξ = 0) :
    Subsingleton (H1 c.pt M) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  suffices H : ∀ z : H1 c.pt M, z = 0 from (H z₁).trans (H z₂).symm
  intro z
  obtain ⟨j, ξ, rfl⟩ := exists_res1_eq_of_isLimit hc p hp M z
  obtain ⟨j', a, ha⟩ := h j ξ
  have hw : c.π.app j' ≫ (E.map a).left = c.π.app j := c.w a
  rw [← hw, res1_comp]
  have h0 := congrArg (res1 (c.π.app j') M) ha
  rwa [map_zero] at h0

end WeilConjectures.Etale
end

end
