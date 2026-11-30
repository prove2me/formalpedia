-- Prove2me | solution 1 for ColomboPalomar.odd_colombo_determinant_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:52:10.848141+00:00
-- url     : https://prove2.me/submissions/a83ce879-fff4-4b91-8fab-8ba00c6b7c9b

import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
import Definitions.hex_46.hex_27.Def_ColomboGeneralK2_Solution
import Theorems.hex_7b.hex_40.Thm_ColomboGeneralK2_Odd_odd_colombo_determinant_positive


set_option autoImplicit true
open ColomboPalomar
namespace ColomboPalomar
theorem _root_.solution {m r : Nat}
    {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x) :
    0 < Matrix.det
      (fun i j : Fin (2 * m) ↦ (x j - x i) ^ (2 * r + 1)) := by
  exact ColomboGeneralK2.Odd.odd_colombo_determinant_positive hm hmr hx
end ColomboPalomar
