-- Prove2me | solution 1 for WeilConjectures.Etale.localHenselization_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:57.360874+00:00
-- url     : https://prove2.me/submissions/96ba42c6-74e1-4bef-9487-34e8e9ae48b4

import Mathlib
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.localHenselization_maximalIdeal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

variable (R : Type u) [hRingR : CommRing R] [hLocalR : IsLocalRing R]

/-- The maximal ideal of $R^h$ is $\mathfrak m_RR^h$ -/
theorem _root_.solution :
    maximalIdeal (pairHenselization (maximalIdeal R)) =
      (maximalIdeal R).map (algebraMap R (pairHenselization (maximalIdeal R))) := by
  exact WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization (maximalIdeal R)

end WeilConjectures.Etale
end

end
