-- Prove2me | solution 1 for ConvexBodyAffineGeometry.binomPrefix_succ_row
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:47:46.378367+00:00
-- url     : https://prove2.me/submissions/f364e4ac-bce1-4375-b9a1-d00534f3688f

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym

open ConvexBodyAffineGeometry

theorem solution (n m : Nat) :
    binomPrefix (n + 1) (m + 1) = binomPrefix n (m + 1) + binomPrefix n m := by
  induction m with
  | zero =>
    simp only [binomPrefix, choose]
    have h0 := binom_pascal_sym.1 n
    have h1 := binom_pascal_sym.1 (n + 1)
    omega
  | succ m ih =>
    change binomPrefix (n + 1) (m + 1) + choose (n + 1) (m + 2)
         = (binomPrefix n (m + 1) + choose n (m + 2)) + (binomPrefix n m + choose n (m + 1))
    rw [ih]
    have hch : choose (n + 1) (m + 2) = choose n (m + 1) + choose n (m + 2) := rfl
    omega
