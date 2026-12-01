-- Prove2me | solution 1 for HILL.PRG.corollary_6_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T22:48:43.944013+00:00
-- url     : https://prove2.me/submissions/25c13e83-71ec-4393-94cf-73d57fa7a1b9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions
import Theorems.hex_79.hex_0b.Thm_HILL_PRG_lemma_6_1
import Theorems.hex_7f.hex_3c.Thm_HILL_PRG_lemma_6_5

open HILL.PRG in
/-- Corollary 6.6 = Lemma 6.1 + Lemma 6.5. -/
theorem solution (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F)
    (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (hk : ∀ n, 1 ≤ n → 125 * n ^ 3 ≤ k n)
    (h hp : HashFamily) (hh : h.IsUniversal) (hhp : hp.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n) :
    CompIndist (m64 F k) (fun n => outLen64 F h hp n (k n))
      (fun n => binaryLawD64 F h hp n (k n))
      (fun n => binaryLawE64 F h hp n (k n) (m64 F k n)) := by
  intro A
  by_contra hA
  obtain ⟨a, ha, hna⟩ := lemma_6_5 F hf hOWF k hkpt hk h hp hh hhp hin hout hpin hpout A hA
  exact hna (lemma_6_1 F hf hOWF h hh hin hout a ha)

