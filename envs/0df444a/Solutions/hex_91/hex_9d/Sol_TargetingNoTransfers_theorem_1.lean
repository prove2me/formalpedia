-- Prove2me | solution 1 for TargetingNoTransfers.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:45:29.541621+00:00
-- url     : https://prove2.me/submissions/3002a244-8eac-48b8-95d1-0f45c46de48b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a1.hex_48.Thm_TargetingNoTransfers_proposition_8
import Theorems.hex_be.hex_86.Thm_TargetingNoTransfers_lemma_3
import Theorems.hex_4b.hex_f9.Thm_TargetingNoTransfers_lemma_4

open MeasureTheory TargetingNoTransfers

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    IsOptimal1 P.G P.lam P.s x ↔ PreprocTransport P q := by
  rw [proposition_8 P hP q x hx, ← lemma_4 P hP q x hx]
  exact ⟨lemma_3 P hP q x hx, fun ⟨γ, hγ⟩ => ⟨γ, hγ.1⟩⟩
