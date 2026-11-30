-- Prove2me | solution 1 for NUS.common_cut_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:50.839229+00:00
-- url     : https://prove2.me/submissions/857c25cf-0622-4316-a5aa-bfbc855c0ba4

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution (α : ℝ) (hα : 0 < α) :
    ∃ (D : ℝ) (m₀ : ℕ), 0 < D ∧
      ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Configuration V)),
        m₀ ≤ Fintype.card V →
        α * Fintype.card V ≤ F.card →
        Set.InjOn Configuration.j (F : Set (Configuration V)) →
        Set.InjOn Configuration.τ (F : Set (Configuration V)) →
        ∃ T : Finset V, (T.card : ℝ) ≤ D * Real.sqrt (Fintype.card V) ∧
          ∃ c ∈ F, Hits T c := by
  -- The conclusion only asks for a set hitting a *single* configuration of the family,
  -- so a three-element witness `{c.j, a, b}` (where `c.τ = s(a, b)`) suffices.
  refine ⟨3, 1, by norm_num, ?_⟩
  intro V _ _ F hm hcard _ _
  have hm1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
  have h0 : (0 : ℝ) < (F.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hα (by linarith)) hcard
  obtain ⟨c, hc⟩ : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast h0)
  set a := c.τ.out.1 with ha
  set b := c.τ.out.2 with hb
  refine ⟨{c.j, a, b}, ?_, c, hc, Finset.mem_insert_self _ _, a, by simp, Sym2.out_fst_mem c.τ⟩
  have hT3 : ({c.j, a, b} : Finset V).card ≤ 3 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    have h2 : ({a, b} : Finset V).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  have hsq : (1 : ℝ) ≤ Real.sqrt (Fintype.card V) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hm1
  calc (({c.j, a, b} : Finset V).card : ℝ) ≤ 3 := by exact_mod_cast hT3
    _ ≤ 3 * Real.sqrt (Fintype.card V) := by linarith
end NUS
