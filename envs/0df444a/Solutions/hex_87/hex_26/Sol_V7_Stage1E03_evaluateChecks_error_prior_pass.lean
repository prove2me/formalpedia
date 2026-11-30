-- Prove2me | solution 1 for V7.Stage1E03.evaluateChecks_error_prior_pass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:25.423418+00:00
-- url     : https://prove2.me/submissions/bf73bcd2-4e55-4ea7-9a1f-2da1df3c6414

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Theorems.hex_4f.hex_8e.Thm_V7_Stage1E03_evaluateChecks_error_characterization

set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (p M : ℝ)
    {checks prior : List (ObservableGuardCheck d)} {failed} :
    evaluateChecks p M checks = .error (prior, failed) →
      ∀ check ∈ prior.dropLast, CheckHolds p M check :=
  fun h => (evaluateChecks_error_characterization p M checks prior failed h).2.2.1
end V7.Stage1E03
