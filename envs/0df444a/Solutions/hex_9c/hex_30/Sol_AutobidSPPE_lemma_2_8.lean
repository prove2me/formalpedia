-- Prove2me | solution 1 for AutobidSPPE.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:57.99813+00:00
-- url     : https://prove2.me/submissions/1cfb95c3-6b86-4044-ac24-00a0f88d2afc

import Mathlib
import Definitions.hex_dc.hex_9e.Def_AutobidSPPE_Lib_LA
open AutobidSPPE

theorem solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hup : ∀ i j : Fin m, i < j → A i j = -1)
    (hpos : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (A i j) 0 < 1)
    (hdiag : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (-A i j) 0 < A i i) :
    PriceRobust.Stability.IsPMatrix A := by
  apply AutobidSPPE.lemma_2_8_core <;> assumption
