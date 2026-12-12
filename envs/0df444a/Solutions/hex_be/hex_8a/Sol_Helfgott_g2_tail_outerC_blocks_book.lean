-- Prove2me | solution 1 for Helfgott.g2_tail_outerC_blocks_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T17:03:09.633314+00:00
-- url     : https://prove2.me/submissions/df9ca272-9b38-4023-bc5c-ac8e08e56c41

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore
import Theorems.hex_1a.hex_93.Thm_Helfgott_g2_tail_outerC_2500_book
import Theorems.hex_0a.hex_af.Thm_Helfgott_g2_tail_outerC_tail2500_book

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open Finset
open TernaryGoldbach.MinorArcs.G2TailNum

theorem hIco : ∑ i ∈ Finset.Ico 2500 5000, termC sV.tv sV.dl.reverse (2 * i + 1) = (Finset.range 2500).sum (fun k => termC sV.tv sV.dl.reverse (2 * (2500 + k) + 1)) := Finset.sum_Ico_eq_sum_range (fun i => termC sV.tv sV.dl.reverse (2 * i + 1)) 2500 5000

theorem hfirst : ∑ i ∈ Finset.range 2500, termC sV.tv sV.dl.reverse (2 * i + 1) = 37962590509405135902762710755962021178322699223449524695264936 := ((outerC_eq _ _ _).symm).trans Helfgott.g2_tail_outerC_2500_book

theorem solution : ∑ i ∈ Finset.range 2500, termC sV.tv sV.dl.reverse (2 * i + 1) + ∑ i ∈ Finset.Ico 2500 5000, termC sV.tv sV.dl.reverse (2 * i + 1) = 39974717715721261117728802693483729514802697639698853009160571 :=
  ((congrArg (fun X => ∑ i ∈ Finset.range 2500, termC sV.tv sV.dl.reverse (2 * i + 1) + X) hIco).trans
    (congrArg (fun X => X + (Finset.range 2500).sum (fun k => termC sV.tv sV.dl.reverse (2 * (2500 + k) + 1))) hfirst)).trans
  ((congrArg (fun X => 37962590509405135902762710755962021178322699223449524695264936 + X) Helfgott.g2_tail_outerC_tail2500_book).trans
    (by omega : 37962590509405135902762710755962021178322699223449524695264936 + 2012127206316125214966091937521708336479998416249328313895635 = 39974717715721261117728802693483729514802697639698853009160571))
