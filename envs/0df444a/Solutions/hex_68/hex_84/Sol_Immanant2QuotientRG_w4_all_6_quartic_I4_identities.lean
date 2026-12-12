-- Prove2me | solution 1 for Immanant2QuotientRG.w4_all_6_quartic_I4_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:17:37.355857+00:00
-- url     : https://prove2.me/submissions/1b0c4685-9b88-45c4-82a8-2286b9afec1c

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution :
    let e2 := polyAk 2; let e6 := polyAk 6; let e10 := polyAk 10; let e14 := polyAk 14
    let o4 := polyAk 4; let o8 := polyAk 8; let o12 := polyAk 12; let o16 := polyAk 16
    let ae := polyProd [e2, e6, e10, e14]
    let ao := polyProd [o4, o8, o12, o16]
    -- (2,2)
    let b22e := polyProd [[-8], [1, 2], e2, e6, e10]
    let c22e := polyProd [[24], polyPow [1, 2] 2, e2, e6]
    let f22e := polyProd [[768], polyPow [1, 2] 2, polyPow e2 2, polyPow e6 2, e10]
    let b22o := polyProd [[-8], [1, 2], o4, o8, o12]
    let c22o := polyProd [[24], polyPow [1, 2] 2, o4, o8]
    let f22o := polyProd [[768], polyPow [1, 2] 2, polyPow o4 2, polyPow o8 2, o12]
    -- (3,1)
    let b31e := polyProd [[-8], [-1, 2], e2, e6, e10]
    let c31e := polyProd [[8], [-3, 2], [5, 6], e2, e6]
    let f31e := polyProd [[128], polyPow e2 2, polyPow e6 2, e10, i4_31_even]
    let b31o := polyProd [[-8], [-1, 2], o4, o8, o12]
    let c31o := polyProd [[8], [-3, 2], [5, 6], o4, o8]
    let f31o := polyProd [[128], polyPow o4 2, polyPow o8 2, o12, i4_31_odd]
    -- (4,)
    let b4e := polyProd [[-8], [-5, 2], e2, e6, e10]
    let c4e := polyProd [[24], [-5, 2], [-3, 2], e2, e6]
    let f4e := polyProd [[384], [1, 1], [4, 1], [-5, 2], polyPow e2 2, polyPow e6 2, e10]
    let b4o := polyProd [[-8], [-5, 2], o4, o8, o12]
    let c4o := polyProd [[24], [-5, 2], [-3, 2], o4, o8]
    let f4o := polyProd [[384], [2, 1], [3, 1], [-5, 2], polyPow o4 2, polyPow o8 2, o12]
    polyTrim (polyQuarticI4 ae b22e c22e) = polyTrim f22e ∧
    polyTrim (polyQuarticI4 ao b22o c22o) = polyTrim f22o ∧
    polyTrim (polyQuarticI4 ae b31e c31e) = polyTrim f31e ∧
    polyTrim (polyQuarticI4 ao b31o c31o) = polyTrim f31o ∧
    polyTrim (polyQuarticI4 ae b4e c4e) = polyTrim f4e ∧
    polyTrim (polyQuarticI4 ao b4o c4o) = polyTrim f4o := by
  decide
