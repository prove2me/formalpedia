-- Prove2me | solution 1 for EvenCycleListing723.Main.ram_listing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:09:27.552436+00:00
-- url     : https://prove2.me/submissions/62bd4ece-be44-425b-831b-56c190b94506

import Definitions.hex_04.hex_04.Def_EvenCycleListing723_RAM_Q_Ram

set_option autoImplicit false
open EvenCycleListing723.Main

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    ∃ (P : Program) (C b q : ℕ), 0 < C ∧ 0 < b ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (W : ℕ), requiredWidth b n ≤ W →
        ∃ t : ℕ, haltsListing P k G W t ∧
          t ≤ softBudget C q n (n ^ 2 + cycleCount G k + exploration G k) :=
  ECL.ram_listing_main k hk
