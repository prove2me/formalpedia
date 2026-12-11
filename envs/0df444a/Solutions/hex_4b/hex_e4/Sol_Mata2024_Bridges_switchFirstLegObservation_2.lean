-- Prove2me | solution 2 for Mata2024.Bridges.switchFirstLegObservation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:34:52.114008+00:00
-- url     : https://prove2.me/submissions/727b37f8-085e-4e93-8819-7e9cc9d1f144

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, t < S.hold 0 ω →
      (S.X t ω,S.H t ω) = (S.driver (0,i) ω t,i) := by
  obtain ⟨-, -, -, -, -, -, hae, -⟩ := hS
  filter_upwards [hae i] with ω hω
  obtain ⟨h0, hpos, -, hHX⟩ := hω
  intro t ht
  have hseg : segmentIndex S t ω = 0 := by
    unfold segmentIndex
    have hset : {n : ℕ | epoch S n ω ≤ t} = {0} := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hn
        by_contra hne
        have hle : S.hold 0 ω ≤ epoch S n ω := by
          unfold epoch
          exact Finset.single_le_sum (f := fun k => S.hold k ω) (fun _ _ => zero_le)
            (Finset.mem_range.mpr (Nat.pos_of_ne_zero hne))
        exact absurd (lt_of_le_of_lt (hle.trans hn) ht) (lt_irrefl _)
      · rintro rfl
        simp [epoch]
    rw [hset, csSup_singleton]
  obtain ⟨hH, hX⟩ := hHX t
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [hX]
    simp [concatenated, hseg, h0, epoch]
  · rw [hH, hseg, h0]
