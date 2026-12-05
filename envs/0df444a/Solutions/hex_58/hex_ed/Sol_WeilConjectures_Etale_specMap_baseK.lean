-- Prove2me | solution 1 for WeilConjectures.Etale.specMap_baseK
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:09.087736+00:00
-- url     : https://prove2.me/submissions/d0bb4720-5180-41cd-a79e-540f2683a007

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.specMap_baseK`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

/-- $\operatorname{Spec}$ of the map $A\to K$ -/
theorem _root_.solution : Spec.map (baseK t) = t := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective t
  congr 1
  simp only [baseK, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

end WeilConjectures.Etale
end

end
