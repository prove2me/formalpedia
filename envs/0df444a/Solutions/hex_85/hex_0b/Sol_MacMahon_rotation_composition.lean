-- Prove2me | solution 1 for MacMahon.rotation_composition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:27:56.029482+00:00
-- url     : https://prove2.me/submissions/18173846-bfcd-4859-b180-c973f368ea7f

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
theorem _root_.solution : ∀ r s : Fin 24, ∃ t : Fin 24,
    ∀ f : Fin 6, rotations t f = rotations r (rotations s f) := by decide +kernel
end MacMahon
