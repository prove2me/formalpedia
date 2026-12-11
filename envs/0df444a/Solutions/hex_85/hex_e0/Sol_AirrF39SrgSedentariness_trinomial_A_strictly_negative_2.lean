-- Prove2me | solution 2 for AirrF39SrgSedentariness.trinomial_A_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:32:15.668119+00:00
-- url     : https://prove2.me/submissions/42fa8051-c938-4688-914c-3927992ffe46

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1) :
    f * f + g * g ≥ 2 := by
  have h1 : f * f ≥ 1 := Nat.mul_le_mul hf hf
  have h2 : g * g ≥ 1 := Nat.mul_le_mul hg hg
  omega
