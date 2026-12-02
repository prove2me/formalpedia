-- Prove2me | solution 1 for SquareMaximality.Dual.squarePrefixMultiplierUpperBound_four_of_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:14:00.585519+00:00
-- url     : https://prove2.me/submissions/404b1414-a13e-4ff4-875a-eaec41f94da1

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
import Theorems.hex_99.hex_44.Thm_SquareMaximality_Dual_squareGrid_containsUnitSquare
import Theorems.hex_0c.hex_83.Thm_SquareMaximality_Dual_squareGrid_le_faceLattice
import Theorems.hex_35.hex_f5.Thm_SquareMaximality_Dual_wordsPrefixMultiplier_eq_two_add_twoForestResistance


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hboundary : SquareBoundaryPrefixMultiplierOne)
    (hcomplete : SquareCompleteStepResistanceUpperBound) :
    SquarePrefixMultiplierUpperBound 4 := by
  intro n k hk
  let p := (wordsOnPageOrderIso (squareGridCoord n)).toEquiv ⟨k, hk⟩
  by_cases hpx : 0 < p.1.1
  · by_cases hpy : p.2.1 + 1 < n
    · let hsquare := squareGrid_containsUnitSquare p hpx hpy
      have hcoord : squareGridCoord n
          ((wordsOnPageOrderIso (squareGridCoord n)).toEquiv ⟨k, hk⟩) =
          (p.1.1 - 1 + 1, p.2.1) := by
        change (p.1.1, p.2.1) = (p.1.1 - 1 + 1, p.2.1)
        congr 1
        omega
      have heq := wordsPrefixMultiplier_eq_two_add_twoForestResistance
        (squareGrid n) (squareGridCoord n) k hk (p.1.1 - 1, p.2.1)
        (squareGrid_le_faceLattice n) hsquare hcoord
      have hres := hcomplete n k hk hpx hpy
      rw [heq]
      linarith
    · have htop : p.2.1 + 1 = n := by omega
      rw [hboundary n k hk (Or.inr htop)]
      norm_num
  · have hleft : p.1.1 = 0 := Nat.eq_zero_of_not_pos hpx
    rw [hboundary n k hk (Or.inl hleft)]
    norm_num
end SquareMaximality.Dual
