-- Prove2me | solution 1 for BootstrapPercolationCore.bp_extensive_and_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:41:40.428024+00:00
-- url     : https://prove2.me/submissions/4c5724e8-828f-431b-ab1d-f79330d9714b

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V
import Theorems.hex_cb.hex_63.Thm_BootstrapPercolationCore_sumFin_le

open BootstrapPercolationCore

theorem solution {n : Nat} (Adj : Fin n → Fin n → Bool) (r : Nat) :
    (∀ A, SubSet A (bpStep Adj r A)) ∧
    (∀ A B, SubSet A B → SubSet (bpStep Adj r A) (bpStep Adj r B)) ∧
    (∀ t A B, SubSet A B → SubSet (bpIter Adj r t A) (bpIter Adj r t B)) := by
  have hext : ∀ A, SubSet A (bpStep Adj r A) := by
    intro A v hv
    unfold bpStep
    rw [hv]; rfl
  have hstep : ∀ A B, SubSet A B → SubSet (bpStep Adj r A) (bpStep Adj r B) := by
    intro A B hAB v hv
    unfold bpStep at hv ⊢
    cases hAv : A v
    · simp only [hAv, Bool.false_or] at hv
      have hle : r ≤ nbrCount Adj A v := of_decide_eq_true hv
      have hcnt : nbrCount Adj A v ≤ nbrCount Adj B v := by
        unfold nbrCount
        apply sumFin_le
        intro u
        cases hAdj : Adj v u
        · simp
        · cases hAu : A u
          · simp
          · have hBu := hAB u hAu
            simp [hBu]
      have hge : decide (r ≤ nbrCount Adj B v) = true := decide_eq_true (Nat.le_trans hle hcnt)
      rw [hge]
      cases B v <;> rfl
    · have hBv := hAB v hAv
      rw [hBv]; rfl
  refine ⟨hext, hstep, ?_⟩
  intro t
  induction t with
  | zero => intro A B hAB; exact hAB
  | succ t ih =>
    intro A B hAB
    unfold bpIter
    exact hstep _ _ (ih A B hAB)
