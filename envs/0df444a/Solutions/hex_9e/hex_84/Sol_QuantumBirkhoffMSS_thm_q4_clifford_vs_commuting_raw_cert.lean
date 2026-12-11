-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_q4_clifford_vs_commuting_raw_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:42:15.887814+00:00
-- url     : https://prove2.me/submissions/5274029d-4ad3-4305-bb9a-f8f9a3050db0

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    let C0 := mkHad clifG1 clifG2 clifG3 1 1 1
    let C1 := mkHad clifG1 clifG2 clifG3 1 (-1) (-1)
    let C2 := mkHad clifG1 clifG2 clifG3 (-1) 1 (-1)
    let C3 := mkHad clifG1 clifG2 clifG3 (-1) (-1) 1
    let K0 := mkHad commG1 commG2 commG3 1 1 1
    let K1 := mkHad commG1 commG2 commG3 1 (-1) (-1)
    let K2 := mkHad commG1 commG2 commG3 (-1) 1 (-1)
    let K3 := mkHad commG1 commG2 commG3 (-1) (-1) 1
    mat4FrobSq (mat4Add (mat4Mul clifG1 clifG2) (mat4Mul clifG2 clifG1)) = 0 ∧
    mat4FrobSq (mat4Add (mat4Mul clifG1 clifG3) (mat4Mul clifG3 clifG1)) = 0 ∧
    mat4FrobSq (mat4Add (mat4Mul clifG2 clifG3) (mat4Mul clifG3 clifG2)) = 0 ∧
    mat4D4 C0 C1 C2 C3 = 2400 ∧ mat4D4 K0 K1 K2 K3 = 2688 ∧
    2400 * 216 = 25 * (12 * 12 * 12 * 12) ∧ 2688 * 54 = 7 * (12 * 12 * 12 * 12) := by
  decide
