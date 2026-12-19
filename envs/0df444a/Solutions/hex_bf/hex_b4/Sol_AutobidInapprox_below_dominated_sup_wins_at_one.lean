-- Prove2me | solution 1 for AutobidInapprox.below_dominated_sup_wins_at_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:38:05.203706+00:00
-- url     : https://prove2.me/submissions/6f90bd33-1804-4f7d-a4cd-3e5ccf4869e4

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (i : N) (m : N → ℝ) (hm1 : 1 ≤ m i)
    (hlt : m i < sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi})
    (hm : ∀ o, o ≠ i → 1 ≤ m o ∧ m o ≤ I.M) (j : S) (htop : I.IsTopBid m i j) :
    (∀ o, o ≠ i → m o * I.val o j < I.val i j) ∧ I.highestOther m i j ≤ I.val i j := by
  set D := {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} with hD
  have hne : D.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Real.sSup_empty] at hlt
    linarith
  obtain ⟨mi, hmiD, hmi⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨m', hm'lt, -, hdom⟩ := hmiD.2
  have key : ∀ o, o ≠ i → m o * I.val o j < I.val i j := fun o ho =>
    hdom m hm j (fun o' _ => by
      have h1 := htop o'
      unfold Instance.bid at h1
      calc m o' * I.val o' j ≤ m i * I.val i j := h1
        _ ≤ m' * I.val i j := mul_le_mul_of_nonneg_right (by linarith) (hv i j)) o ho
  refine ⟨key, ?_⟩
  unfold Instance.highestOther
  refine (Finset.fold_max_le _).2 ⟨hv i j, fun o ho => ?_⟩
  exact (key o (Finset.ne_of_mem_erase ho)).le
