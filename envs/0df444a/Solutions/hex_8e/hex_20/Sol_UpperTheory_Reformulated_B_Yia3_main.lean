-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Yia3.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:33:11.1597+00:00
-- url     : https://prove2.me/submissions/097d1871-0295-4ba5-b24e-e4ecdb751666

import Mathlib
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yia3
theorem _root_.solution :
    ∀ (r : ℝ), (0 : ℝ) < r → ∀ (k : ℕ), (↑(r ^ (2 : ℕ)) : ℂ) ^ ((↑k : ℂ) / (2 : ℂ)) = (↑r : ℂ) ^ k := by
  intro r hr k
  have hr2 : (0 : ℝ) ≤ r ^ (2 : ℕ) := by positivity
  have hcast : ((↑k : ℂ) / (2 : ℂ)) = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_cpow hr2]
  have hreal : (r ^ (2 : ℕ)) ^ ((k : ℝ) / 2) = r ^ k := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    have : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [hreal]
  push_cast
  rfl
end UpperTheory.Reformulated.B.Yia3
