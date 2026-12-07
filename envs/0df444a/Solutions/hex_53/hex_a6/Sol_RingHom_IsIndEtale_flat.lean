-- Prove2me | solution 1 for RingHom.IsIndEtale.flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:50.453666+00:00
-- url     : https://prove2.me/submissions/940c41e9-6555-42a5-8d27-f9d60e130dde

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Definitions.hex_dc.hex_87.Def_FiniteFields_Etale_IndEtaleFlatness

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `RingHom.IsIndEtale.flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.flat_of_presentation from Definitions.hex_dc.hex_87.Def_FiniteFields_Etale_IndEtaleFlatness

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace RingHom

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

open IsIndEtale in

theorem _root_.solution {f : A →+* B} (hf : f.IsIndEtale) : f.Flat := by
  obtain ⟨P⟩ := hf
  exact WeilConjectures.Etale.flat_of_presentation P

end RingHom
end

end
