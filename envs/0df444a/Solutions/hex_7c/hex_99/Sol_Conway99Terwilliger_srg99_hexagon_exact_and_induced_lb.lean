-- Prove2me | solution 1 for Conway99Terwilliger.srg99_hexagon_exact_and_induced_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:21:58.991526+00:00
-- url     : https://prove2.me/submissions/90995625-2c43-413c-9c75-f14659c5eb63

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    let tr6 : Nat := 14^6 + 54 * 3^6 + 44 * 4^6
    let n : Nat := 99
    let k : Nat := 14
    let t : Nat := 231
    let c4 : Nat := 2079
    let e : Nat := 693
    let w2 : Nat := n * k
    let p3 : Nat := n * k * (k - 1) / 2 - 3 * t
    let w3 : Nat := 12 * p3 + 60 * t
    let claw : Nat := n * (k * (k - 2) * (k - 4) / 6)
    let k3p : Nat := 3 * t * (k - 2)
    let p4 : Nat := e * (k - 2)^2 - 4 * c4
    let bow : Nat := n * (k / 2) * (k / 2 - 1) / 2
    let c4p : Nat := 4 * c4 * (k - 2)
    let rem : Nat := tr6 - (w2 + w3 + 12 * claw + 6 * p4 + 24 * k3p + 72 * c4 + 12 * c4p + 24 * bow)
    tr6 = 7749126 ∧
    rem % 12 = 0 ∧
    rem / 12 = 429660 ∧
    693 * (12 * 11 / 2) = 45738 ∧
    5 * 41580 - 2 * 8316 = 191268 ∧
    429660 - (45738 + 191268) = 192654 := by decide
