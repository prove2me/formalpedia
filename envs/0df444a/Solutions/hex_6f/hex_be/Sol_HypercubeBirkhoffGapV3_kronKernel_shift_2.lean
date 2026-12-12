-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.kronKernel_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:34:53.373194+00:00
-- url     : https://prove2.me/submissions/221e8dad-e4c1-4caf-b375-b76518c66ae4

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_59.hex_0b.Thm_HypercubeBirkhoffGapV3_spinBit_low

open HypercubeBirkhoffGapV3

theorem solution (a b : Int) (i k L : Nat) :
    kronKernel a b i (k + 2 ^ L) L = kronKernel a b i k L := by
  have haux : ∀ m, m ≤ L → kronKernel a b i (k + 2 ^ L) m = kronKernel a b i k m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [kronKernel, ih (by omega), spinBit_low k m L (by omega)]
  exact haux L (Nat.le_refl L)
