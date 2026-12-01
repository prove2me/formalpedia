-- Prove2me | solution 1 for HILL.PRG.lemma_6_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:11:18.856024+00:00
-- url     : https://prove2.me/submissions/6d31dd4a-cd2a-4100-bf95-3415702a3525
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions
import Theorems.hex_aa.hex_39.Thm_HILL_PRG_lemma_6_5_reduction
import Theorems.hex_04.hex_c8.Thm_HILL_PRG_owf_degeneracy_bound

open HILL.PRG in
theorem solution (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F)
    (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (hk : ∀ n, 1 ≤ n → 125 * n ^ 3 ≤ k n)
    (h hp : HashFamily) (hh : h.IsUniversal) (hhp : hp.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (A : Adv)
    (hA : ¬ Negligible (fun n => advantage A n (m64 F k) (outLen64 F h hp n (k n))
      (binaryLawD64 F h hp n (k n)) (binaryLawE64 F h hp n (k n) (m64 F k n)))) :
    ∃ a : ℕ → ℕ, IsPoly a ∧ ¬ CompIndist a (fun n => F.ℓ n + h.outLen n + n + h.keyLen n + 1 + n)
      (fun n => lawOn ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n)
        (fun z => padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.2 ++ z.1.2 ++ ip z.1.1.1 z.2 :: z.2))
      (fun n => lawOn (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) ×ˢ
          (Finset.univ : Finset Bool))
        (fun z => padTo (F.f 0 n z.1.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.1.2 z.1.1.1.1).take (z.1.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.1.2 ++ z.1.1.2 ++ z.2 :: z.1.2)) :=
  lemma_6_5_reduction F hf hOWF.1 (owf_degeneracy_bound F hf hOWF) k hkpt hk h hp hh hhp
    hin hout hpin hpout A hA
