-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_scalarJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:22.671827+00:00
-- url     : https://prove2.me/submissions/c73e5bc6-4879-4ddd-99d2-5db9c1a2343b

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_db.hex_50.Thm_O3_Stage2RouteB_abs_powerDuality_coordinate


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r a : ℝ} (hr : 1 < r) :
    |O3.Experimental.scalarJ r a| = |a| ^ (r - 1) := by
  exact O3.Stage2RouteB.abs_powerDuality_coordinate (a := a) hr
end V7.Stage5AboveTwoLower.S5AHessianContinuity
