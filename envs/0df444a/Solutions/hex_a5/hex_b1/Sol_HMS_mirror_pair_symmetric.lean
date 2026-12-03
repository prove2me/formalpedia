-- Prove2me | solution 1 for HMS.mirror_pair_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:00.191982+00:00
-- url     : https://prove2.me/submissions/e57c2e33-0ae9-44f5-9c1b-e3dfe5b72598

import Definitions.hex_43.hex_2e.Def_HMS

set_option autoImplicit false

theorem solution (n : ℕ) (mp : HMS.MirrorPair n) :
    ∀ p q, p ≤ n → q ≤ n → mp.hY p q = mp.hX (n - p) q := by
  intro p q hp hq
  have h := (mp.hmirror (n - p) q (Nat.sub_le n p) hq).symm
  simpa only [Nat.sub_sub_self hp] using h
