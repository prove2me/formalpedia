-- Prove2me | solution 1 for V7.Stage1E03.fullShape_guard_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:04.06407+00:00
-- url     : https://prove2.me/submissions/4ad2ac65-62ec-4a9a-80a5-0bfba14e8569

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
import Theorems.hex_cd.hex_35.Thm_V7_Stage1E03_fullShape_trace_exact
import Theorems.hex_80.hex_51.Thm_V7_Stage1E03_fullShape_pairs


set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (cached : CachedPair d)
    (hcached : cached.observation = inst.oracle.observe x0)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report) :
    GuardDataExact cached inst.oracle report := by
  refine ⟨?_, ?_⟩
  · rw [hcached]
    rfl
  · intro check hmem
    have hpairs := fullShape_pairs hshape check hmem
    have htrace := fullShape_trace_exact inst eps M n report hshape
    have hexactx := htrace check.xPair hpairs.1
    have hexacty := htrace check.yPair hpairs.2
    refine ⟨?_, ?_, hexactx, hexacty⟩
    · exact Or.inr hpairs.1
    · exact Or.inr hpairs.2
end V7.Stage1E03
