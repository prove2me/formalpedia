-- Prove2me | solution 1 for Conway99Terwilliger.srg99_krein_49_scaled_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:18:10.361452+00:00
-- url     : https://prove2.me/submissions/862f9c7c-036a-43f8-8de3-fd7bf3c1ff70

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (1629 : Nat) > 0 ∧ (1188 : Nat) > 0 ∧ (968 : Nat) > 0 ∧
    (1458 : Nat) > 0 ∧ (649 : Nat) > 0 ∧
    (49 + 1629 + 968 : Nat) = 49 * 54 ∧
    (1188 + 1458 : Nat) = 49 * 54 ∧
    (968 + 1188 : Nat) = 49 * 44 ∧
    (49 + 1458 + 649 : Nat) = 49 * 44 ∧
    (44 * 1188 : Nat) = 54 * 968 ∧
    (44 * 1458 : Nat) = 54 * 1188 := by decide
