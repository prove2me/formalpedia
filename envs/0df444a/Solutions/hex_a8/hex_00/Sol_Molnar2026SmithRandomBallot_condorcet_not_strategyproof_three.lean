-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.condorcet_not_strategyproof_three
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:37:55.815179+00:00
-- url     : https://prove2.me/submissions/ada42f43-393a-406e-8d9f-1f004e887b97

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Theorems.hex_13.hex_db.Thm_Molnar2026SmithRandomBallot_condorcet_consistent_not_strategyproof
import Mathlib

open Molnar2026SmithRandomBallot

theorem solution (F : Finset (Fin 3) → Profile (Fin 3) 3 → Fin 3 → ℚ)
    (hlot : ∀ (A : Finset (Fin 3)) (R : Profile (Fin 3) 3), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R))
    (hcond : ∀ (A : Finset (Fin 3)) (R : Profile (Fin 3) 3) (x : Fin 3), IsProfileOn A R →
      IsCondorcetWinner R A x → F A R x = 1) :
    ¬ ∀ (A : Finset (Fin 3)) (R R' : Profile (Fin 3) 3) (i : Fin 3), IsProfileOn A R →
      IsProfileOn A R' → (∀ j, j ≠ i → R' j = R j) → ∀ u : Fin 3 → ℚ, Represents (R i) u →
      expUtil A u (F A R') ≤ expUtil A u (F A R) :=
  condorcet_consistent_not_strategyproof (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)
    (by decide) (by decide) 3 (by decide) (le_refl 3) F hlot hcond
