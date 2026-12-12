-- Prove2me | solution 1 for Immanant2QuotientRG.w4_mu211_both_quartic_discriminant_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:17:53.978361+00:00
-- url     : https://prove2.me/submissions/53faaa9d-8e3b-462f-8df7-8131cf148640

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution :
    let e2 := polyAk 2; let e6 := polyAk 6; let e10 := polyAk 10; let e14 := polyAk 14
    let o4 := polyAk 4; let o8 := polyAk 8; let o12 := polyAk 12; let o16 := polyAk 16
    let ae := polyProd [e2, e6, e10, e14]
    let be := polyProd [[-8], [3, 2], e2, e6, e10]
    let ce := polyProd [[8], [5, 2], [1, 6], e2, e6]
    let de := polyProd [[-32], [-1, 2], [3, 2], [5, 2], e2]
    let ee := polyProd [[16], [-1, 2], [1, 2], [3, 2], [5, 2]]
    let fe := polyProd [[-268435456], polyPow [0, 1] 2, [-3, 1], [-1, 2], [3, 2],
                        polyPow [5, 2] 2, polyPow e2 3, polyPow e6 2, e10, k_even_w4]
    let ao := polyProd [o4, o8, o12, o16]
    let bo := polyProd [[-8], [3, 2], o4, o8, o12]
    let co := polyProd [[8], [5, 2], [1, 6], o4, o8]
    let do_ := polyProd [[-32], [-1, 2], [3, 2], [5, 2], o4]
    let eo := polyProd [[16], [-1, 2], [1, 2], [3, 2], [5, 2]]
    let fo := polyProd [[-268435456], [-2, 1], [-1, 1], [-1, 2], [3, 2],
                        polyPow [5, 2] 2, polyPow o4 3, polyPow o8 2, o12, k_odd_w4]
    polyTrim (polyQuarticDisc ae be ce de ee) = polyTrim fe ∧
    polyTrim (polyQuarticDisc ao bo co do_ eo) = polyTrim fo := by
  decide
