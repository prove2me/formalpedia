-- Prove2me | solution 1 for LovaszTriangleFree.cert_g40_circulant_triangle_free_and_11regular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:44:44.985132+00:00
-- url     : https://prove2.me/submissions/0a9afb98-2240-4404-a2a0-6cdb4c6043d0

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution : checkCirculantTF 40 11 S40_champ = true ∧
    (S40_champ.foldl (fun acc s => acc + (if s % 2 == 0 then (1 : Int) else -1)) 0 = -9) := by
  exact ⟨by decide +kernel, by decide +kernel⟩
