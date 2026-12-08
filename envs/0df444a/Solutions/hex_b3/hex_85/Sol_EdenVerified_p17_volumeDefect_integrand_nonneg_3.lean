-- Prove2me | solution 3 for EdenVerified.p17_volumeDefect_integrand_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:03.310927+00:00
-- url     : https://prove2.me/submissions/91cd295f-0997-4f3b-a7f1-7262054d0f48

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
theorem solution :
    ∀ (c τ : ℝ) (p : PhaseSpace),
    0 ≤ (radiusSq₁ (evolution c τ p) - 1) ^ 2 +
      (radiusSq₂ (evolution c τ p) - 1) ^ 2 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold PhaseSpace; try unfold evolution; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
