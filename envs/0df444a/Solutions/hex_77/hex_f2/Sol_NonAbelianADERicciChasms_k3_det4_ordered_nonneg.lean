-- Prove2me | solution 1 for NonAbelianADERicciChasms.k3_det4_ordered_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:50:02.048998+00:00
-- url     : https://prove2.me/submissions/cb0e8ad0-0ffe-4d47-a1a6-dd0f9638718a

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C
import Theorems.hex_c2.hex_6d.Thm_NonAbelianADERicciChasms_nonneg_mul4

open NonAbelianADERicciChasms

theorem solution (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ k3_det4_ordered a b c := by
  unfold k3_det4_ordered
  have t01 := nonneg_mul4 ha ha ha ha
  have t02 := nonneg_mul4 ha ha ha hb
  have t03 := nonneg_mul4 ha ha ha hc
  have t04 := nonneg_mul4 ha ha hb hb
  have t05 := nonneg_mul4 ha ha hb hc
  have t06 := nonneg_mul4 ha ha hc hc
  have t07 := nonneg_mul4 ha hb hb hb
  have t08 := nonneg_mul4 ha hb hb hc
  have t09 := nonneg_mul4 ha hb hc hc
  have t10 := nonneg_mul4 ha hc hc hc
  have t11 := nonneg_mul4 hb hb hb hb
  have t12 := nonneg_mul4 hb hb hb hc
  have t13 := nonneg_mul4 hb hb hc hc
  have t14 := nonneg_mul4 hb hc hc hc
  have t15 := nonneg_mul4 hc hc hc hc
  omega
