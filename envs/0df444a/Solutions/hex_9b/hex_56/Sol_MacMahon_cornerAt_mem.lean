-- Prove2me | solution 1 for MacMahon.cornerAt_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:06:42.60666+00:00
-- url     : https://prove2.me/submissions/f88a64a5-1e90-40dc-88de-67e49580b646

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
theorem _root_.solution : ∀ i j : Label, i ≠ j → ∀ k : Slot,
    HasCorner (i,j) (cornerAt i j k) := by decide +kernel
end MacMahon
