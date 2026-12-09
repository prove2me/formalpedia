-- Prove2me | solution 1 for Noba2021.Bridges.finiteVerificationClosedUnderApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:17:22.162012+00:00
-- url     : https://prove2.me/submissions/f38387e4-0034-4237-9857-e5d26c550e15

import Theorems.hex_60.hex_55.Thm_Noba2021_Bridges_finiteCashRealToEReal
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (L R : ℝ≥0∞) (β c z w : ℝ)
    (hL : L<⊤) (hR : R<⊤) (u v : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w))
    (h : ∀ n, L.toReal-β*R.toReal+c*u n≤v n) :
    (L:EReal)-(β:EReal)*(R:EReal)+((c*z:ℝ):EReal)≤(w:EReal) := by
  have H := (tendsto_const_nhds (x := L.toReal-β*R.toReal)).add (hu.const_mul c)
  have hR' : L.toReal-β*R.toReal+c*z≤w := le_of_tendsto_of_tendsto H hv (Eventually.of_forall h)
  exact Noba2021.Bridges.finiteCashRealToEReal L R β (c*z) w hL hR hR'
