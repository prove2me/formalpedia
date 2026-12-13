-- Prove2me | solution 1 for Erdos1056.noll_simmons_k16
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:19:13.658645+00:00
-- url     : https://prove2.me/submissions/690ddd95-0f5e-46cc-8ccb-657e7f03d697

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_af.hex_87.Thm_Erdos1056_prime_p
import Theorems.hex_e8.hex_26.Thm_Erdos1056_factorials_congruent

open Finset
open Nat

theorem solution :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 16 → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),
      ∀ i j : Fin 16, (Q i)! ≡ (Q j)! [MOD p] := by
  refine ⟨34614961, Erdos1056.prime_p, ![45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461], Fin.strictMono_iff_lt_succ.2 (by decide), by decide, ?_⟩
  have hQ : ∀ i, (![45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461] : Fin 16 → ℕ) i ∈ ([45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461] : List ℕ) := by decide
  intro i j
  exact (Erdos1056.factorials_congruent _ (hQ i)).trans (Erdos1056.factorials_congruent _ (hQ j)).symm
