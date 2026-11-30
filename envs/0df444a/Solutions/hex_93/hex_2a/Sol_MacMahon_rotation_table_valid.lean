-- Prove2me | solution 1 for MacMahon.rotation_table_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:19:43.676129+00:00
-- url     : https://prove2.me/submissions/0018caa2-fa27-499c-bf2a-44fc186517ea

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations

set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon
namespace MacMahon
theorem _root_.solution : ∀ n : Fin 24,
    ValidAxes (rotations n 0) (rotations n 2) (rotations n 4) ∧
    rotations n = fromAxes (rotations n 0) (rotations n 2) (rotations n 4) := by
  decide +kernel
end MacMahon
