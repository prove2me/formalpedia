-- Prove2me | solution 1 for NUS.departingLive_unit_of_mem_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:24:21.467115+00:00
-- url     : https://prove2.me/submissions/ff600041-491f-4e0c-a245-1bb213bc5427

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_8d.hex_a5.Thm_NUS_departingLive_unit_of_mem_right
import Theorems.hex_da.hex_d2.Thm_NUS_departingLive_comm

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hcard : ν.card ≤ 2) (hmem : i ∈ ν)
    (hne : ν ≠ {i, j}) : IsUnitRelation (departingLive i j ν) := by
  have hne' : ν ≠ {j, i} := by
    intro h
    apply hne
    rw [h, Multiset.pair_comm]
  rw [departingLive_comm i j ν]
  exact departingLive_unit_of_mem_right j i ν hcard hmem hne'
end NUS
