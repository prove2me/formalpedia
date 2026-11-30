-- Prove2me | solution 1 for O3.Stage9Certificate.auditP_terminal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:46.177089+00:00
-- url     : https://prove2.me/submissions/140c1e26-4f18-49d3-b54d-1aa802cc73e3

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_endpoint



set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    auditP n g (n + 1) = g n := by
  rw [auditP, stage9Theta_endpoint hn]
  ring
end O3.Stage9Certificate
