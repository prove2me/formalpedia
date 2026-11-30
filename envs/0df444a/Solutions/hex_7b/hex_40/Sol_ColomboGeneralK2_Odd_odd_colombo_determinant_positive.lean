-- Prove2me | solution 1 for ColomboGeneralK2.Odd.odd_colombo_determinant_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:07.131538+00:00
-- url     : https://prove2.me/submissions/0365ee84-630f-497e-a543-514b2685b1b2

import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
import Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
import Theorems.hex_af.hex_55.Thm_ColomboGeneralK2_Odd_odd_colombo_pfaffian_sign
import Theorems.hex_8d.hex_71.Thm_ColomboGeneralK2_Odd_powerDifference_skew
import Theorems.hex_6a.hex_66.Thm_ColomboGeneralK2_det_pos_of_recursivePf_ne_zero


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m r : Nat}
    {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x) :
    0 < (powerDifference x (2 * r + 1)).det := by
  have hsign := odd_colombo_pfaffian_sign hm hmr hx
  have hpf : recursivePf m (powerDifference x (2 * r + 1)) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  exact det_pos_of_recursivePf_ne_zero _ (powerDifference_skew r x) hpf
end ColomboGeneralK2.Odd
