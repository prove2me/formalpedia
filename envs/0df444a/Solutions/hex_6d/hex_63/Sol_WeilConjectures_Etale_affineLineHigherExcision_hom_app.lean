-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineHigherExcision_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:54.252098+00:00
-- url     : https://prove2.me/submissions/fad27655-6c97-4caf-93f9-236b6de6a443

import Mathlib
import Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
import Theorems.hex_c2.hex_54.Thm_WeilConjectures_Etale_affineLineNaturalMap_polynomial

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineHigherExcision_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The excision isomorphism of the affine line is the natural map of Freitag–Kiehl II 1.9 -/
theorem _root_.solution (A : Type) [CommRing A] (M : Ab.{1}) :
    (affineLineHigherExcision A).hom.app M = affineLineNaturalMap A M := by
  have : IsClosedImmersion (infι A) := isClosedImmersion_infι A
  rw [← affineLineNaturalMap_polynomial A M, Functor.map_comp]
  change 𝟙 _ ≫ _ ≫ _ = _
  rw [Category.id_comp]
  rfl

end WeilConjectures.Etale
end

end
