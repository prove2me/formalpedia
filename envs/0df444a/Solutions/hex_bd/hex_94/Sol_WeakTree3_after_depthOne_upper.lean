-- Prove2me | solution 1 for WeakTree3.after_depthOne_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:46:37.574915+00:00
-- url     : https://prove2.me/submissions/64649f02-3e66-4f2d-aa6c-34f8ca308ae8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
import Theorems.hex_21.hex_ad.Thm_WeakTree3_Native_after_depthOne_upper_cert

theorem solution (xs : List WeakTree3.RootedTree)
    (bad : (WeakTree3.starTree :: WeakTree3.forkTree 2 0 0 :: xs).Pairwise
      (fun a b => ¬ WeakTree3.Embeds a b))
    (fit : WeakTree3.RowCharging.Fits
      (fun t : WeakTree3.RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 844424930131964 := by
  exact WeakTree3.Native.after_depthOne_upper_cert xs bad fit
