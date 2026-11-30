-- Prove2me | solution 1 for ColomboGeneralK2.Odd.hasAdjacentGap_of_total_dispersion_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:26.2809+00:00
-- url     : https://prove2.me/submissions/1c4c683b-8fc8-4cf2-bb44-53ef0a673c22

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_bd.hex_94.Thm_ColomboGeneralK2_Odd_embeddingDispersion_eq_zero_iff

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {k r c : Nat} (rows : Fin (k + 1) ↪o Fin r)
    (cols : Fin (k + 1) ↪o Fin c)
    (hdisp : 0 < embeddingDispersion rows + embeddingDispersion cols) :
    HasAdjacentGap rows ∨ HasAdjacentGap cols := by
  by_contra h
  rw [not_or] at h
  have hr := (embeddingDispersion_eq_zero_iff rows).mpr h.1
  have hc := (embeddingDispersion_eq_zero_iff cols).mpr h.2
  omega
end ColomboGeneralK2.Odd
