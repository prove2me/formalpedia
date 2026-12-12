-- Prove2me | solution 1 for Helfgott.g2_tail_outerC_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T17:14:35.610963+00:00
-- url     : https://prove2.me/submissions/8d1b084a-d8c6-40de-b45b-62aca40c5f21

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore
import Theorems.hex_be.hex_8a.Thm_Helfgott_g2_tail_outerC_blocks_book

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open Finset
open TernaryGoldbach.MinorArcs.G2TailNum

/-- Index split, stated with the summand as a function argument so that instantiating it
at the kernel summand reproduces the sibling node's left-hand side verbatim. -/
theorem mysplit3 (f : ℕ → ℕ) :
    (Finset.range 5000).sum f = (Finset.range 2500).sum f + (Finset.Ico 2500 5000).sum f :=
  (Finset.sum_range_add_sum_Ico f (by omega : (2500 : ℕ) ≤ 5000)).symm

/-- The full 5000-term partial sum equals the target constant. -/
theorem hsum5000 : (Finset.range 5000).sum (fun i => termC sV.tv sV.dl.reverse (2 * i + 1)) = 39974717715721261117728802693483729514802697639698853009160571 :=
  (mysplit3 (fun i => termC sV.tv sV.dl.reverse (2 * i + 1))).trans Helfgott.g2_tail_outerC_blocks_book

theorem solution : outerC sV.tv sV.dl.reverse 5000 = 39974717715721261117728802693483729514802697639698853009160571 :=
  (outerC_eq _ _ _).trans hsum5000
