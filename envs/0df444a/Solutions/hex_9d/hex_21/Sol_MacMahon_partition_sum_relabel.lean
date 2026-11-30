-- Prove2me | solution 1 for MacMahon.partition_sum_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:12:34.116342+00:00
-- url     : https://prove2.me/submissions/4c53df79-b97c-40c3-a097-cad5286d73b5

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (e : Equiv.Perm Label) (a : Inventory) (s : Finset Label) :
    (∑ p, twoTriangles s p * relabel e a p) =
      ∑ p, twoTriangles (s.map e.toEmbedding) p * a p := by
  rw [← (e.prodCongr e).sum_comp (fun p => twoTriangles (s.map e.toEmbedding) p * a p)]
  apply Finset.sum_congr rfl
  intro p _
  simp [twoTriangles, relabel, Prod.map]
end MacMahon
