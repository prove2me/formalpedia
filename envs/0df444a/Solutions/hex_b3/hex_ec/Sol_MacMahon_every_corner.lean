-- Prove2me | solution 1 for MacMahon.every_corner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:06:48.184134+00:00
-- url     : https://prove2.me/submissions/ebb5b4bc-2967-4766-a134-ee50fa09aa16

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon
theorem _root_.solution : ∀ c : Corner, ∃ i j : Label, i ≠ j ∧
    ∃ k : Slot, cornerAt i j k = c := by decide +kernel
end MacMahon
