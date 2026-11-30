-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedInverseCountThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:35:45.977447+00:00
-- url     : https://prove2.me/submissions/d9afece7-2c50-469b-bee5-0184ee0755ed

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (N : NNReal → Nat) (M : Nat → NNReal)
    (hL : ∀ t, L t w = ∑ i ∈ Finset.range (N t+1), M i)
    (s : NNReal) (n : Nat)
    (hlo : (∑ i ∈ Finset.range n, M i) ≤ s)
    (hhi : s < ∑ i ∈ Finset.range (n+1), M i) :
    inverseLocalTime L s w =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ N t}) := by
  have hm : Monotone (fun k : Nat => ∑ i ∈ Finset.range k, M i) := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_subset_range.mpr hab
    · intro i _ _
      exact zero_le
  have he : {t : NNReal | s < L t w} = {t | n ≤ N t} := by
    ext t
    change s < L t w ↔ n ≤ N t
    rw [hL]
    constructor
    · intro ht
      by_contra! hn
      exact (not_lt_of_ge ((hm (Nat.succ_le_of_lt hn)).trans hlo)) ht
    · intro ht
      exact hhi.trans_le (hm (Nat.succ_le_succ ht))
  unfold inverseLocalTime
  rw [he]
