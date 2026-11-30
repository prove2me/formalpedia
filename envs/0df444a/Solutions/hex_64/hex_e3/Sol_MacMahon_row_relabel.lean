-- Prove2me | solution 1 for MacMahon.row_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:12:21.239639+00:00
-- url     : https://prove2.me/submissions/1108fa2e-c8e0-4671-883c-ba13d4367773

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
theorem _root_.solution (e : Equiv.Perm Label) (a : Inventory) (i : Label) :
    row (relabel e a) i = row a (e i) :=
  Equiv.sum_comp e (fun j => a (e i, j))
end MacMahon
