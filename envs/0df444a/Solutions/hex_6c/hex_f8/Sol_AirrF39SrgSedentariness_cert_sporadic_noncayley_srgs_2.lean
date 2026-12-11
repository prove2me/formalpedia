-- Prove2me | solution 2 for AirrF39SrgSedentariness.cert_sporadic_noncayley_srgs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:37:04.881936+00:00
-- url     : https://prove2.me/submissions/3e1b0d66-f93d-43fe-891b-0ff14beed25b

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution :
    (1 + 28 + 21 = 50 ∧ 7 + 28 * 2 = 21 * 3 ∧ 7 * 7 + 28 * 4 + 21 * 9 = 50 * 7 ∧ 28 ≥ 21 + 2) ∧
    (1 + 77 + 22 = 100 ∧ 22 + 77 * 2 = 22 * 8 ∧ 22 * 22 + 77 * 4 + 22 * 64 = 100 * 22 ∧ 77 ≥ 22 + 2) ∧
    (1 + 252 + 22 = 275 ∧ 112 + 252 * 2 = 22 * 28 ∧ 112 * 112 + 252 * 4 + 22 * 784 = 275 * 112 ∧ 252 ≥ 22 + 2) :=
  ⟨⟨by omega, by omega, by omega, by omega⟩,
   ⟨by omega, by omega, by omega, by omega⟩,
   ⟨by omega, by omega, by omega, by omega⟩⟩
