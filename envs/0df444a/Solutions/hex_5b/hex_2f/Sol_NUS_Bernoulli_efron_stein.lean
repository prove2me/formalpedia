-- Prove2me | solution 1 for NUS.Bernoulli.efron_stein
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:01.462205+00:00
-- url     : https://prove2.me/submissions/3ee78606-23c5-4cb8-963f-67b9a597955d

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_48.hex_9e.Thm_NUS_Bernoulli_expect_const
import Theorems.hex_82.hex_59.Thm_NUS_Bernoulli_efron_stein_option
import Theorems.hex_b9.hex_45.Thm_NUS_Bernoulli_efron_stein_of_equiv
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (F : (ι → Bool) → ℝ) :
    var θ F ≤ expect θ fun ω => ∑ t, (F ω - F (Function.update ω t false)) ^ 2 := by
  classical
  let P := fun (a : Type u) [fa : Fintype a] =>
    ∀ da : DecidableEq a, @EfronProperty a fa da
  have hall : P ι := Fintype.induction_empty_option (P := P)
    (fun a b _ e ha => by
      intro db
      letI : DecidableEq b := db
      unfold EfronProperty
      intro θ h0 h1 G
      letI : Fintype a := Fintype.ofEquiv b e.symm
      let da : DecidableEq a := Classical.decEq a
      letI : DecidableEq a := da
      exact efron_stein_of_equiv e.symm θ (ha da θ h0 h1) G)
    (by
      intro de
      letI : DecidableEq PEmpty := de
      unfold EfronProperty
      intro θ h0 h1 G
      let w₀ : PEmpty → Bool := fun x => nomatch x
      have hG : G = fun _ => G w₀ := by
        funext w
        exact congrArg G (Subsingleton.elim _ _)
      rw [hG]
      simp [var, expect_const])
    (fun a _ ha => by
      intro dopt
      let da : DecidableEq a := Classical.decEq a
      letI : DecidableEq a := da
      letI : DecidableEq (Option a) := dopt
      unfold EfronProperty
      intro θ h0 h1 G
      exact efron_stein_option θ h0 h1 (ha da θ h0 h1) G)
    ι
  exact hall (inferInstance : DecidableEq ι) θ hθ0 hθ1 F
end NUS.Bernoulli
