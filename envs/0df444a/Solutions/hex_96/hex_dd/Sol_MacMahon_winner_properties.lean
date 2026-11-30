-- Prove2me | solution 1 for MacMahon.winner_properties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:31:48.236845+00:00
-- url     : https://prove2.me/submissions/370e7efa-bfd2-4878-93e6-73f45cd339a7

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
theorem _root_.solution : ∀ b : Fin 10,
    DiagonalZero (winner b) ∧ total (winner b) = 12 ∧ ∀ p, winner b p ≤ 1 := by
  unfold DiagonalZero total
  decide +kernel
end MacMahon
