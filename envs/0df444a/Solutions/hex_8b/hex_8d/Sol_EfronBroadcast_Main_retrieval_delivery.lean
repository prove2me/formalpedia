-- Prove2me | solution 1 for EfronBroadcast.Main.retrieval_delivery
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:29:13.553151+00:00
-- url     : https://prove2.me/submissions/d92395c2-d71c-4d47-aa7f-ab8c78b4aa41
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5f.hex_64.Def_EfronBroadcast_Main_Ladder
import Theorems.hex_26.hex_7a.Thm_EfronBroadcast_Main_retrieval_resolution
import Theorems.hex_e1.hex_94.Thm_EfronBroadcast_Main_retrieval_no_false_blame
set_option autoImplicit false

open EfronBroadcast.Main in
theorem solution (k t : ℕ) (ht : t < 2 ^ k) (κ : ℕ) (I : LadderInstance (2 ^ k) k)
    (hG : ComparisonFamily κ k I.G) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (hadv : I.Admissible adv t) (hv : I.Valid adv.corruptions)
    (hq : IsCorrect adv.corruptions I.q) (hs : ∃ p ∈ I.P, IsCorrect adv.corruptions p) :
    I.M ≤ (ladderRecvState I adv (ladderE k)).A.card := by
  obtain ⟨p, hp, hpc⟩ := hs
  by_contra hlt
  exact retrieval_no_false_blame k t ht κ I hG adv hadv hv hq (ladderE k) p hp hpc
    (retrieval_resolution k t ht κ I hG adv hadv hv hq (by omega) p hp)
