-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.prism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:52.196676+00:00
-- url     : https://prove2.me/submissions/9341fb5b-dfa7-40bd-bfcd-b94cb4636e0e

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Theorems.hex_54.hex_97.Thm_PositivityTheory_KB_ChainCochainPairing_pr_sub
import Theorems.hex_c8.hex_47.Thm_PositivityTheory_KB_ChainCochainPairing_succAbove_succ_eq_cons
import Theorems.hex_fa.hex_7f.Thm_PositivityTheory_KB_ChainCochainPairing_cob_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution (n : ℕ) (F : (Fin (n + 1) → Y) → ℝ) (a b : Fin (n + 1) → Y) :
    pr (n + 1) (cob F) a b +
        ∑ l : Fin (n + 1), (-1 : ℝ) ^ (l : ℕ) * pr n F (fun j => a (l.succAbove j)) (fun j => b (l.succAbove j)) =
      F b - F a := by
  induction n with
  | zero =>
    have h0 : (fun j : Fin 1 => (Fin.cons (a 0) b : Fin 2 → Y) ((0 : Fin 2).succAbove j)) = b := by
      funext j; simp
    have h1 : (fun j : Fin 1 => (Fin.cons (a 0) b : Fin 2 → Y) ((1 : Fin 2).succAbove j)) = a := by
      funext j; fin_cases j; rfl
    show cob F (Fin.cons (a 0) b) - 0 + ∑ l : Fin 1, (-1 : ℝ) ^ (l : ℕ) * 0 = F b - F a
    unfold cob
    rw [Fin.sum_univ_two, h0, h1]
    simp
    ring
  | succ n ih =>
    set v := a 0
    set Fv : (Fin (n + 1) → Y) → ℝ := fun u => F (Fin.cons v u) with hFv
    set S1 := ∑ l : Fin (n + 1), (-1 : ℝ) ^ (l : ℕ) *
      pr n Fv (fun j => Fin.tail a (l.succAbove j)) (fun j => Fin.tail b (l.succAbove j))
    set S2 := ∑ l : Fin (n + 1), (-1 : ℝ) ^ (l : ℕ) * Fv (fun j => b ((Fin.succ l).succAbove j))
    have hterm : ∀ l : Fin (n + 1),
        (-1 : ℝ) ^ ((Fin.succ l : Fin (n + 2)) : ℕ) *
            pr (n + 1) F (fun j => a ((Fin.succ l).succAbove j)) (fun j => b ((Fin.succ l).succAbove j)) =
          (-1 : ℝ) ^ (l : ℕ) * pr n Fv (fun j => Fin.tail a (l.succAbove j)) (fun j => Fin.tail b (l.succAbove j)) -
            (-1 : ℝ) ^ (l : ℕ) * Fv (fun j => b ((Fin.succ l).succAbove j)) := by
      intro l
      rw [succAbove_succ_eq_cons a l]
      have ht : Fin.tail (fun j => b ((Fin.succ l).succAbove j)) = fun j => Fin.tail b (l.succAbove j) := by
        funext j; simp [Fin.tail, Fin.succ_succAbove_succ]
      simp only [pr, Fin.cons_zero, Fin.tail_cons, ht, Fin.val_succ, pow_succ]
      ring
    have hsum : ∑ l : Fin (n + 2), (-1 : ℝ) ^ (l : ℕ) *
          pr (n + 1) F (fun j => a (l.succAbove j)) (fun j => b (l.succAbove j)) =
        pr (n + 1) F (Fin.tail a) (Fin.tail b) + S1 - S2 := by
      rw [Fin.sum_univ_succ]
      simp only [hterm, Finset.sum_sub_distrib, Fin.val_zero, pow_zero, one_mul]
      rw [add_sub_assoc]
      rfl
    have hcob : cob Fv b = Fv (Fin.tail b) - S2 := by
      unfold cob
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hcone : cob F (Fin.cons v b) = F b - cob Fv b := cob_cons F v b
    have hpr : pr (n + 1) (fun x => cob F (Fin.cons v x)) (Fin.tail a) (Fin.tail b) =
        pr (n + 1) F (Fin.tail a) (Fin.tail b) - pr (n + 1) (cob Fv) (Fin.tail a) (Fin.tail b) := by
      rw [← pr_sub]
      congr 1
      funext x
      exact cob_cons F v x
    have hFa : Fv (Fin.tail a) = F a := by
      simp only [hFv, v, Fin.cons_self_tail]
    have ih' := ih Fv (Fin.tail a) (Fin.tail b)
    show cob F (Fin.cons v b) - pr (n + 1) (fun x => cob F (Fin.cons v x)) (Fin.tail a) (Fin.tail b) + _ = _
    rw [hsum, hcone, hpr]
    linarith
end PositivityTheory.KB.ChainCochainPairing
