-- Prove2me | solution 3 for CohnElkies.upperGammaLaplaceRate_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:03:38.818095+00:00
-- url     : https://prove2.me/submissions/55b8b543-322e-45f8-8992-2baf9501cb7b

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
theorem solution
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (k : ℕ) :
    0 < η + 2 * (k : ℝ) / ℓ := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
