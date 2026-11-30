-- Prove2me | solution 1 for MacMahon.partition_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:34:35.965691+00:00
-- url     : https://prove2.me/submissions/f70460d7-3474-4744-b4e8-855d666c5502

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution : ∀ s : Finset Label, s.card = 3 →
    ∃ b : Fin 10, twoTriangles s = winner b := by decide +kernel
end MacMahon
