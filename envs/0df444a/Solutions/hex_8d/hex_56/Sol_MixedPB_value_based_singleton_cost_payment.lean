-- Prove2me | solution 1 for MixedPB.value_based_singleton_cost_payment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:59:52.256022+00:00
-- url     : https://prove2.me/submissions/9339bba6-0ae8-4edc-9e23-34ac1cf78cd5

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (p : P) (vstar : ℝ) (i : Fin n) :
    valueBasedPayment I I.cost {p} vstar i =
      if i ∈ supporters I p then
        I.cost p / max ((supporters I p).card : ℝ) vstar
      else 0 := by
  have hc := (I.cost_pos p).ne'
  have hv : projectValue I I.cost p = (supporters I p).card := by
    unfold projectValue; field_simp
  unfold valueBasedPayment
  by_cases hi : i ∈ supporters I p
  · have hpi : p ∈ I.approvals i := by simpa [supporters] using hi
    rw [if_pos hi, show ({p} : Finset P) ∩ I.approvals i = {p} by
      rw [Finset.singleton_inter_of_mem hpi], Finset.sum_singleton, hv]
  · have hpi : p ∉ I.approvals i := by simpa [supporters] using hi
    rw [if_neg hi, show ({p} : Finset P) ∩ I.approvals i = ∅ by
      rw [Finset.singleton_inter_of_notMem hpi], Finset.sum_empty]
