-- Prove2me | solution 1 for HMS.k3_betti_poincare_duality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:50.046889+00:00
-- url     : https://prove2.me/submissions/7e693f35-9186-4beb-a233-3156e605c6b4

import Definitions.hex_43.hex_2e.Def_HMS

set_option autoImplicit false

theorem solution (k : Fin 5) :
    HMS.k3Betti k = HMS.k3Betti ⟨4 - k.val, by have := k.isLt; omega⟩ := by
  fin_cases k <;> rfl
