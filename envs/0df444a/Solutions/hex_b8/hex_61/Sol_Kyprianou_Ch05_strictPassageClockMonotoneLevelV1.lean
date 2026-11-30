-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageClockMonotoneLevelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:13.5168+00:00
-- url     : https://prove2.me/submissions/3579a89b-8812-43d5-a390-2f7677f0ce34

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The strict passage clock increases with the spatial threshold, by reverse inclusion of the time superlevel sets. -/
theorem solution
    (f : NNReal → ℝ) (hm : Monotone f) (hz : f 0 = 0)
    (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    T (r,f) ≤ T (x,f) := by
  rw [hT r f hr hm hz,hT x f (hr.trans_le hrx) hm hz]
  apply sInf_le_sInf
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,⟨ht.1,hrx.trans_lt ht.2⟩,rfl⟩
