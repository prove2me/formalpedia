-- Prove2me | solution 1 for CliffordSchurWeyl.thm17_parity_obstruction_k6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:31:38.347712+00:00
-- url     : https://prove2.me/submissions/ec263146-fd87-4e89-94c1-05a118588f05

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (n1 n2 n3 n4 : Int) (hsum : n1 + n2 + n3 + n4 = 6) :
    let s1 := (n1 + n2) - (n3 + n4)
    let s2 := (n1 + n3) - (n2 + n4)
    let s3 := (n1 + n4) - (n2 + n3)
    s1 + s2 + s3 = 4 * n1 - 6 ∧ ¬(s1 = 0 ∧ s2 = 0 ∧ s3 = 0) :=
  ⟨by omega, fun ⟨h1, h2, h3⟩ => by omega⟩
