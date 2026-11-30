-- Prove2me | solution 1 for Kyprianou.Ch05.jointMonotonePassageClockBorelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:46.700733+00:00
-- url     : https://prove2.me/submissions/0f717a44-affd-457d-b9e5-2630d5c9d82b

import Theorems.hex_0b.hex_27.Thm_Kyprianou_Ch01_monotoneStrictUpperClockInfEqRational
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- A countable rational infimum gives a jointly measurable strict passage clock for every positive spatial level on monotone paths starting at zero. -/
theorem solution :
    ∃ T : ℝ × (NNReal → ℝ) → ENNReal, Measurable T ∧
      ∀ (x : ℝ) (f : NNReal → ℝ), 0 < x → Monotone f → f 0 = 0 →
        T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
          {t : NNReal | 0 < t ∧ x < f t}) := by
  classical
  let T : ℝ × (NNReal → ℝ) → ENNReal := fun z =>
    ⨅ r : ℚ, if z.1 < z.2 (Real.toNNReal (r : ℝ)) then
      (Real.toNNReal (r : ℝ) : ENNReal) else ⊤
  refine ⟨T,?_,?_⟩
  · exact Measurable.iInf fun r => Measurable.ite
      (measurableSet_lt measurable_fst ((measurable_pi_apply _).comp measurable_snd))
      measurable_const measurable_const
  · intro x f hx hm hz
    have h := Kyprianou.Ch01.monotoneStrictUpperClockInfEqRational
      (fun t => ENNReal.ofReal (f t)) (ENNReal.ofReal_mono.comp hm) (ENNReal.ofReal x)
    simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le] at h
    have he : {z : ENNReal | ∃ u : NNReal, (u : ENNReal) = z ∧ x < f u} =
        (fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t} := by
      ext z
      constructor
      · rintro ⟨u,rfl,hu⟩
        have hp : 0 < u := by
          by_contra! h0
          have : u = 0 := le_antisymm h0 bot_le
          rw [this,hz] at hu
          exact (not_lt_of_ge hx.le) hu
        exact ⟨u,⟨hp,hu⟩,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,rfl,hu.2⟩
    change T (x,f) = _
    rw [← he]
    exact h.symm
