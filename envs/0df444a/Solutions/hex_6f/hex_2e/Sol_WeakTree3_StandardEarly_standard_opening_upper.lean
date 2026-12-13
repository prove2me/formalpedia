-- Prove2me | solution 1 for WeakTree3.StandardEarly.standard_opening_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:45:59.523438+00:00
-- url     : https://prove2.me/submissions/95c1ddcf-4f37-45ba-8124-962f0dea5202
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
import Theorems.hex_ca.hex_72.Thm_WeakTree3_Native_standard_opening_upper_cert

theorem solution (xs : List WeakTree3.RootedTree)
    (fit : ∀ i : Fin xs.length, (xs.get i).vertices.length ≤ 6 + i.val)
    (bad : (WeakTree3.starTree :: WeakTree3.combTree :: xs).Pairwise
      (fun p q => ¬ WeakTree3.Embeds p q)) :
    2 + xs.length ≤ 3 * 2^48 - 8 := by
  exact WeakTree3.Native.standard_opening_upper_cert xs fit bad
