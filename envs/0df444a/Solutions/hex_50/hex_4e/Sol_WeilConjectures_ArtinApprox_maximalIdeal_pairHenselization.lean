-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:35.035746+00:00
-- url     : https://prove2.me/submissions/0c5c09a8-e069-47fe-80f3-83e6414639bf

import Mathlib
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Local

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The maximal ideal of the henselization along a maximal ideal -/
theorem _root_.solution [I.IsMaximal] :
    maximalIdeal (pairHenselization I) = I.map (algebraMap A (pairHenselization I)) :=
  (eq_maximalIdeal (isMaximal_map_pairHenselization I)).symm

end Local

end WeilConjectures.ArtinApprox
end

end
