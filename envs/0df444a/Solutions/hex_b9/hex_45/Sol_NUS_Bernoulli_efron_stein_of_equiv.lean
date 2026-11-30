-- Prove2me | solution 1 for NUS.Bernoulli.efron_stein_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:48:31.138066+00:00
-- url     : https://prove2.me/submissions/306dc49d-fde3-4186-baea-6d57ba7f4067

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_07.hex_f5.Thm_NUS_Bernoulli_expect_reindexOutcome
import Theorems.hex_db.hex_29.Thm_NUS_Bernoulli_var_reindexOutcome
import Theorems.hex_81.hex_67.Thm_NUS_Bernoulli_switchEnergy_reindexOutcome

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (θ : ℝ)
    (h : ∀ G : (b → Bool) → ℝ,
      var θ G ≤ expect θ fun w => ∑ u, (G w - G (Function.update w u false)) ^ 2)
    (F : (a → Bool) → ℝ) :
    var θ F ≤ expect θ fun w => ∑ t, (F w - F (Function.update w t false)) ^ 2 := by
  let G : (b → Bool) → ℝ := fun w => F (reindexOutcome e w)
  rw [var_reindexOutcome e θ F]
  rw [expect_reindexOutcome e θ
    (fun w => ∑ t, (F w - F (Function.update w t false)) ^ 2)]
  have hG := h G
  apply hG.trans_eq
  apply congrArg (expect θ)
  funext w
  exact switchEnergy_reindexOutcome e F w
end NUS.Bernoulli
