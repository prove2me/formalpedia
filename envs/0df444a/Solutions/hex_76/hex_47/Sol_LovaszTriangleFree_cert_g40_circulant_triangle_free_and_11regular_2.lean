-- Prove2me | solution 2 for LovaszTriangleFree.cert_g40_circulant_triangle_free_and_11regular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:48:20.118062+00:00
-- url     : https://prove2.me/submissions/8ffc5974-7c4e-4eea-93b2-83af8880e261

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkCirculantTF 40 11 S40_champ = true ∧
    (S40_champ.foldl (fun acc s => acc + (if s % 2 == 0 then (1 : Int) else -1)) 0 = -9) := by
  decide
