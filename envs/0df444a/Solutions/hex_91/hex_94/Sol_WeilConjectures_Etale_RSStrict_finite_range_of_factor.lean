-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.finite_range_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:19:35.726514+00:00
-- url     : https://prove2.me/submissions/bfe6a9f1-6408-4af7-b5b7-a365a04c5527

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.finite_range_of_factor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.RSStrict

/-- The image of a factor bounds the image of the composite -/
theorem _root_.solution {A B C : Ab.{1}} (f : A ⟶ C) (g : B ⟶ C)
    (h : A ⟶ B) (w : h ≫ g = f) (n : ℕ)
    (H : Finite (Set.range g) ∧ Nat.card (Set.range g) ≤ n) :
    Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ n := by
  let : Finite (Set.range g) := H.1
  have hfin : (Set.range g).Finite := Set.toFinite _
  have hs : Set.range f ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨h x, ConcreteCategory.congr_hom w x⟩
  exact ⟨(hfin.subset hs).to_subtype, (Nat.card_mono hfin hs).trans H.2⟩

end WeilConjectures.Etale.RSStrict
end

end
