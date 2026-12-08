-- Prove2me | solution 3 for GroundTheory.Global.logLatticeProdMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:44.578477+00:00
-- url     : https://prove2.me/submissions/a7a5f93b-baec-40f2-b9bb-9bc335df45fd

import Mathlib
import Definitions.hex_e3.hex_f9.Def_GroundTheory_GlobalFields_HerbrandQuotients_UnitsHerbrand
import Definitions.hex_23.hex_5e.Def_GroundTheory_GlobalFields_HerbrandQuotients_UnitsHerbrandValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.Units NumberField.InfinitePlace MulAction Module
open scoped TensorProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
omit [NumberField L]
theorem solution (m : logLattice L) (n : ℤ) :
    logLatticeProdMap (m, n) = (m : InfinitePlace L → ℝ) + n • (1 : InfinitePlace L → ℝ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold InfinitePlace; first | rfl | simp_all | ring | omega | grind | aesop)
