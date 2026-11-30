-- Prove2me | solution 1 for V7.Stage1E03.fullShape_outcome_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:42:30.821355+00:00
-- url     : https://prove2.me/submissions/ca95f618-5b9d-4f40-ac63-a1491db69f78

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (report : TrialReport d) :
    TrialOutcomeExhaustive report := by
  cases h : report.outcome with
  | success obs => exact Or.inl ⟨obs, h⟩
  | scale check => exact Or.inr (Or.inl ⟨check, h⟩)
  | radius obs => exact Or.inr (Or.inr ⟨obs, h⟩)
end V7.Stage1E03
