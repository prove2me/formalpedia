-- Prove2me | solution 1 for P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:14:19.733443+00:00
-- url     : https://prove2.me/submissions/5f51e372-d490-466f-a563-36350d2fc17e

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_c8.hex_2e.Thm_MarshallHall_GeneralGrushko_binaryRuns_ne_nil
import Theorems.hex_b3.hex_75.Thm_MarshallHall_GeneralGrushko_binaryRuns_isChain
import Theorems.hex_a2.hex_c5.Thm_P2M_MarshallHall_GeneralGrushko_binaryRunTag__eq_2209c089c60e
import Theorems.hex_6e.hex_ef.Thm_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : List (Sum G H)}
    {u : List (Sum G H)} (hv : v ∈ binaryRuns (G := G) (H := H) u) :
    separatedMap (binaryRunTag' (G := G) (H := H) v) = factorWordProd v := by
  have hv' := binaryRuns_ne_nil (G := G) (H := H) hv
  rw [binaryRunTag'_eq v hv']
  exact separatedMap_binaryRunTag hv' (binaryRuns_isChain hv)
end MarshallHall.GeneralGrushko
