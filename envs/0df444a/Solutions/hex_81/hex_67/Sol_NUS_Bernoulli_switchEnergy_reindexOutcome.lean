-- Prove2me | solution 1 for NUS.Bernoulli.switchEnergy_reindexOutcome
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:32:05.145642+00:00
-- url     : https://prove2.me/submissions/605a80e5-cad9-4496-ac7b-e6ac5e98938a

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_2c.hex_08.Thm_NUS_Bernoulli_reindexOutcome_update

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (F : (a → Bool) → ℝ) (w : b → Bool) :
    (∑ u : b, (F (reindexOutcome e w) -
        F (reindexOutcome e (Function.update w u false))) ^ 2) =
      ∑ t : a, (F (reindexOutcome e w) -
        F (Function.update (reindexOutcome e w) t false)) ^ 2 := by
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro t ht
  rw [reindexOutcome_update]
end NUS.Bernoulli
