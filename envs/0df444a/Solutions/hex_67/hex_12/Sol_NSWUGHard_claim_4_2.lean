-- Prove2me | solution 1 for NSWUGHard.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:34.09757+00:00
-- url     : https://prove2.me/submissions/31a3abf0-832e-4d2d-9922-5b5d395e7967

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes
import Theorems.hex_f8.hex_45.Thm_NSWUGHard_Red_decode

noncomputable section
open Classical

open NSWUGHard NSWUGHard.UGInstance in
theorem solution (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hd : 1 ≤ d)
    (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (X : Allocation L.RAgent (L.RGood (ε * τ ^ 2 / (8 * d))))
    (hX : 3 * (Finset.univ.filter (fun u : L.RAgent => L.OwnLargeRecipient X u)).card =
      2 * (L.nA * 3 ^ L.R)) :
    ((L.goodNodes (L.fA X) d τ).card : ℝ) ≤ ε * (L.nB : ℝ) :=
  NSWUGHard.Red.decode L hreg ε τ d hε0 hτ hd hNo (L.fA X)
    (fun a x => by unfold UGInstance.fA; split_ifs <;> norm_num)
