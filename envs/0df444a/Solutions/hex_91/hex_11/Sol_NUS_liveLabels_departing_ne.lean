-- Prove2me | solution 1 for NUS.liveLabels_departing_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:46:36.663274+00:00
-- url     : https://prove2.me/submissions/afae2ecc-20cf-4c98-ae6c-fd7531f280df

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_75.hex_5e.Thm_NUS_mem_rectangle_of_liveLabels_eq_pair

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} (hij : i ≠ j) {t : Sym2 (Fin n)}
    (hout : t ∉ MinimalNUS.rectangle (B.block i) (B.block j)) :
    liveLabels B t ≠ {i, j} := by
  intro h
  exact hout (mem_rectangle_of_liveLabels_eq_pair B hij h)
end NUS
