-- Prove2me | solution 1 for LaborFisherCE.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:23:09.638274+00:00
-- url     : https://prove2.me/submissions/46118e1a-50e2-4780-93e9-b9d621edd654

import Theorems.hex_30.hex_52.Thm_LaborFisherCE_reachable_invariant
import Theorems.hex_d9.hex_99.Thm_LaborFisherCE_small_surplus_prices
open LaborFisherCE

private lemma done_small {n m k} {M : LinearMarket n m k} {eps lam} {s} (h : Reachable M eps lam s)
    (ph : s.phase = Phase.done) : ∀ l, |surplus s.b s.e l| ≤ eps := by
  cases h with
  | refl => contradiction
  | tail _ step =>
    cases step with
    | stop _ hh => exact hh
    | spend => simp [spendMove] at ph; split at ph <;> contradiction
    | earn => simp [earnMove] at ph; split at ph <;> contradiction
    | _ => contradiction

theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (hInt : M.IntegralEndowments) (ε lam : ℝ) (hε : 0 < ε) (hεk : ε < 1 / (k : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (s : AlgState n m k) (hs : Reachable M ε lam s)
    (hdone : s.phase = Phase.done) : M.IsCEPrice s.p := by
  have h := reachable_invariant M hM hA hε hlam1 s hs
  apply small_surplus_prices M hM hInt s h.pp h.bn h.en h.br h.er h.bs h.es
  exact fun l => ((le_abs_self _).trans (done_small hs hdone l)).trans_lt hεk
