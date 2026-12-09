-- Prove2me | solution 1 for YM229.certified_table2_banach_and_table3_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:18:06.776151+00:00
-- url     : https://prove2.me/submissions/2ae1e95b-bd1c-4944-93b3-f7e88465add3

theorem solution :
    -- Table 2 Z^4 (c_0 = 1/2): 50000 * dB <= (100000 - q) * r (verbatim 5-digit Table 2!)
    (50000 * 1993 ≤ (100000 - 50470) * 2012) ∧
    (50000 * 1726 ≤ (100000 - 50457) * 1742) ∧
    (50000 * 1627 ≤ (100000 - 50476) * 1643) ∧
    (50000 * 1409 ≤ (100000 - 50480) * 1423) ∧
    -- Table 2 tilde-D_4 (c_0 = 3/4): 75000 * dB <= (100000 - q) * r (verbatim 5-digit Table 2!)
    (75000 * 1589 ≤ (100000 - 50449) * 2406) ∧
    (75000 * 1376 ≤ (100000 - 50457) * 2084) ∧
    (75000 * 1297 ≤ (100000 - 50461) * 1965) ∧
    (75000 * 1124 ≤ (100000 - 50470) * 1702) ∧
    -- Table 3 curved-saddle coercivity > 2.10x on tilde-D_4 vs Z^4 at delta_B = 0.008:
    (800803 * 100 > 210 * 378360) ∧
    (791524 * 100 > 210 * 374430) ∧
    (782616 * 100 > 210 * 370774) ∧
    (773789 * 100 > 210 * 367291) := by
  decide
