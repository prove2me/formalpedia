-- Prove2me | solution 1 for MacMahon.winner_two_triangles
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:14:29.032373+00:00
-- url     : https://prove2.me/submissions/ded93a8f-85ee-4ed9-b0fd-e1f8cfe4d962

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Theorems.hex_30.hex_af.Thm_MacMahon_triple_card

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution : ∀ b : Fin 10,
    (triple b).card = 3 ∧ winner b = twoTriangles (triple b) :=
  fun b => ⟨triple_card b, rfl⟩
end MacMahon
