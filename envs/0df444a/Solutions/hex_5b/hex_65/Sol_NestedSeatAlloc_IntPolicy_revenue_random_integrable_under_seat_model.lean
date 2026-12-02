-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.revenue_random_integrable_under_seat_model
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:52.872472+00:00
-- url     : https://prove2.me/submissions/b67ed620-a6c5-495a-b979-e2a633a6ab78

import Mathlib
import Theorems.hex_7b.hex_f8.Thm_revenue_integrable_of_seat_model
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ)
    (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p)
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun ω => revenue f p (fun i => X i ω) n s) P := by
  cases n with
  | zero => simpa [revenue] using (integrable_zero Ω ℝ P)
  | succ k => exact revenue_integrable_of_seat_model P X f p hM hp k s hs
