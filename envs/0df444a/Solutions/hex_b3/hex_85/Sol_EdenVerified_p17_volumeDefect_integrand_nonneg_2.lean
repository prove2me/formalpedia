-- Prove2me | solution 2 for EdenVerified.p17_volumeDefect_integrand_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:17:17.565484+00:00
-- url     : https://prove2.me/submissions/e0139452-2c80-42ae-bed1-11c4e9667410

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
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
