-- Prove2me | solution 1 for MacMahon.partition_cover_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:22:06.350313+00:00
-- url     : https://prove2.me/submissions/ff4af01e-cdec-4f7d-8715-14ed179de20c

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Theorems.hex_9d.hex_21.Thm_MacMahon_partition_sum_relabel
public import Theorems.hex_4d.hex_dc.Thm_MacMahon_partition_complete
public import Theorems.hex_bd.hex_bb.Thm_MacMahon_winner_two_triangles


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (e : Equiv.Perm Label) (a : Inventory)
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p) :
    ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * relabel e a p := by
  intro b
  obtain ⟨c, hc⟩ := partition_complete ((triple b).map e.toEmbedding)
    (by simp [(winner_two_triangles b).1])
  change 0 < ∑ p, twoTriangles (triple b) p * relabel e a p
  rw [partition_sum_relabel, hc]
  exact hp c
end MacMahon
