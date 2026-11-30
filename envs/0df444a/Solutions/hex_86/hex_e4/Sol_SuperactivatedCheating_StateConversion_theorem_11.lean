-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:53:46.962673+00:00
-- url     : https://prove2.me/submissions/8c48e869-b429-465c-b579-9db851a0ced0

import Mathlib
import Definitions.hex_fc.hex_3a.Def_SuperactivatedCheating_StateConversion_QuantumGames
import Theorems.hex_75.hex_5c.Thm_SuperactivatedCheating_StateConversion_gameSC_witness

namespace SuperactivatedCheating.StateConversion
end SuperactivatedCheating.StateConversion

open SuperactivatedCheating.StateConversion in
theorem solution :
    ∃ (A B R a b : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype R) (_ : Fintype a)
      (_ : Fintype b) (_ : DecidableEq A) (_ : DecidableEq B) (_ : DecidableEq R)
      (_ : DecidableEq a) (_ : DecidableEq b) (G : QuantumGame A B R a b),
      IsQuantumGame G ∧ localValue G < 1 ∧ ∀ n ≥ 2, localValue (G.rep n) = 1 :=
  ⟨Fin 12, Fin 12, Unit, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    gameSC pWit qWit, gameSC_witness⟩
