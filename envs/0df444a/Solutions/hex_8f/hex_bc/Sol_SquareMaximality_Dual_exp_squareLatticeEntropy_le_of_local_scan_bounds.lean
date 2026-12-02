-- Prove2me | solution 1 for SquareMaximality.Dual.exp_squareLatticeEntropy_le_of_local_scan_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:20:26.75905+00:00
-- url     : https://prove2.me/submissions/a688a02f-1817-4e7b-b8ff-4c2304477af9

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
import Theorems.hex_6a.hex_d2.Thm_SquareMaximality_Dual_squarePrefixMultiplierUpperBound_four_of_local
import Theorems.hex_e6.hex_27.Thm_SquareMaximality_Dual_exp_squareLatticeEntropy_le_of_scan_bounds

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput)
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hboundary : SquareBoundaryPrefixMultiplierOne)
    (hcomplete : SquareCompleteStepResistanceUpperBound)
    (hscan : SquareScanMultiplierUpperBound z X Y hx hy M) :
    Real.exp squareLatticeEntropy ≤ M :=
  exp_squareLatticeEntropy_le_of_scan_bounds hMatrixTree z hx hy
    (squarePrefixMultiplierUpperBound_four_of_local hboundary hcomplete) hscan
end SquareMaximality.Dual
