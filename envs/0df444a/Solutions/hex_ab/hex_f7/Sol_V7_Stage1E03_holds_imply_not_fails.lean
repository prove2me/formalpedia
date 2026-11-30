-- Prove2me | solution 1 for V7.Stage1E03.holds_imply_not_fails
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:08.257745+00:00
-- url     : https://prove2.me/submissions/28d63c4f-b2df-4d80-bbc4-e95e3ea9a31c

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
import Theorems.hex_46.hex_87.Thm_V7_Stage1E03_fullShape_guard_data
import Theorems.hex_c6.hex_d4.Thm_V7_Stage1E03_not_guardFails_of_checkHolds


set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (cached : CachedPair d)
    (hcached : cached.observation = inst.oracle.observe x0)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report)
    (hall : ∀ check ∈ report.checkedGuards, CheckHolds 2 M check) :
    ∀ check ∈ report.checkedGuards,
      ¬ GuardFails 2 M inst.oracle check.failure := by
  have hdata := fullShape_guard_data inst eps M n cached hcached report hshape
  intro check hmem
  exact not_guardFails_of_checkHolds 2 M inst.oracle check
    (hdata.2 check hmem).2.2.1 (hdata.2 check hmem).2.2.2 (hall check hmem)
end V7.Stage1E03
