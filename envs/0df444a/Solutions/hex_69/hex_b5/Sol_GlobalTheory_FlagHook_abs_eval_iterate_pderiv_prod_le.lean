-- Prove2me | solution 1 for GlobalTheory.FlagHook.abs_eval_iterate_pderiv_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:55.924595+00:00
-- url     : https://prove2.me/submissions/de8a081a-e0e2-4e03-9865-10159a227c5c

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
import Theorems.hex_b7.hex_4b.Thm_GlobalTheory_FlagHook_iterate_pderiv_C_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_FlagHook_iterate_pderiv_sum
import Theorems.hex_1a.hex_50.Thm_GlobalTheory_FlagHook_pderiv_prod_of_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution {σ κ : Type} [DecidableEq κ] (i : σ) (v : σ → ℝ)
    (f : κ → MvPolynomial σ ℝ) (e w : κ → ℝ) (T : ℝ) (he : ∀ k, pderiv i (f k) = C (e k))
    (n : ℕ) (S : Finset κ) (hw : ∀ k ∈ S, 0 ≤ w k) (hew : ∀ k ∈ S, |e k| ≤ w k * |eval v (f k)|)
    (hT : ∑ k ∈ S, w k ≤ T) :
    |eval v ((pderiv i)^[n] (∏ k ∈ S, f k))| ≤ T ^ n * |eval v (∏ k ∈ S, f k)| := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    have hT0 : 0 ≤ T := (sum_nonneg hw).trans hT
    rw [Function.iterate_succ_apply, pderiv_prod_of_const i S f e he, iterate_pderiv_sum, map_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ S, |eval v ((pderiv i)^[n] (C (e k) * ∏ l ∈ S.erase k, f l))|
        ≤ ∑ k ∈ S, w k * (T ^ n * |eval v (∏ k ∈ S, f k)|) := by
          refine sum_le_sum fun k hk => ?_
          have h1 := ih (S.erase k) (fun l hl => hw l (mem_of_mem_erase hl))
            (fun l hl => hew l (mem_of_mem_erase hl))
            ((sum_le_sum_of_subset_of_nonneg (erase_subset k S) fun l hl _ => hw l hl).trans hT)
          rw [iterate_pderiv_C_mul, map_mul, eval_C, abs_mul, ← mul_prod_erase S f hk, map_mul,
            abs_mul]
          calc |e k| * |eval v ((pderiv i)^[n] (∏ l ∈ S.erase k, f l))|
              ≤ (w k * |eval v (f k)|) * (T ^ n * |eval v (∏ l ∈ S.erase k, f l)|) :=
                mul_le_mul (hew k hk) h1 (abs_nonneg _) (mul_nonneg (hw k hk) (abs_nonneg _))
            _ = _ := by ring
      _ = (∑ k ∈ S, w k) * (T ^ n * |eval v (∏ k ∈ S, f k)|) := by rw [sum_mul]
      _ ≤ T * (T ^ n * |eval v (∏ k ∈ S, f k)|) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by ring
end GlobalTheory.FlagHook
