-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageShiftHitTimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:53:32.935494+00:00
-- url     : https://prove2.me/submissions/bf2a043c-5127-44ad-b1b1-865cb3331e47

import Theorems.hex_10.hex_ef.Thm_Kyprianou_Ch05_strictMonoHitClockV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- When a shifted strictly increasing path hits the positive residual gap, the original path hits the upper level at the sum of the two times. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (r : NNReal) (x : ℝ) (hx : 0 < x) (hr : f r < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    let g : NNReal → ℝ := fun u => f (r+u)-f r
    let z := x-f r
    T (z,g) ≠ ⊤ → g (T (z,g)).toNNReal = z →
    T (x,f) ≠ ⊤ ∧ f (T (x,f)).toNNReal = x ∧
      (T (x,f)).toNNReal = r+(T (z,g)).toNNReal := by
  dsimp only
  intro hfin he
  let g : NNReal → ℝ := fun u => f (r+u)-f r
  let z := x-f r
  let u := (T (z,g)).toNNReal
  have hhit : f (r+u) = x := by
    change f (r+u)-f r = x-f r at he
    linarith
  have hclock := (hT x f hx hf.monotone hz).trans
    (strictMonoHitClockV1 f hf (r+u) x hhit)
  change T (x,f) ≠ ⊤ ∧ f (T (x,f)).toNNReal = x ∧ (T (x,f)).toNNReal = r+u
  rw [hclock,ENNReal.toNNReal_coe]
  exact ⟨ENNReal.coe_ne_top,hhit,rfl⟩
