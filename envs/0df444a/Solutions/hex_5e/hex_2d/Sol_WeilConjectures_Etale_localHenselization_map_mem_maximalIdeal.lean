-- Prove2me | solution 1 for WeilConjectures.Etale.localHenselization_map_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:05.810257+00:00
-- url     : https://prove2.me/submissions/e259eee8-7141-45f5-9db3-9c1afedfe742

import Mathlib
import Theorems.hex_20.hex_45.Thm_WeilConjectures_Etale_localHenselization_local_and_maximalIdeal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.localHenselization_map_mem_maximalIdeal`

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

/-- Elements of $\mathfrak m_R$ stay in the maximal ideal of $R^h$ -/
theorem _root_.solution
    (R : Type u) [hRingR : CommRing R] [hLocalR : IsLocalRing R]
    (t : R) (ht : t ∈ maximalIdeal R) :
    algebraMap R (pairHenselization (maximalIdeal R)) t ∈
      maximalIdeal (pairHenselization (maximalIdeal R)) := by
  rw [(localHenselization_local_and_maximalIdeal R).2]
  exact Ideal.mem_map_of_mem (algebraMap R (pairHenselization (maximalIdeal R))) ht

end WeilConjectures.Etale
end

end
