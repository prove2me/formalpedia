-- Prove2me | solution 1 for Mata2024.Bridges.regimeDiscountContractionFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T14:16:31.474981+00:00
-- url     : https://prove2.me/submissions/455ae470-654d-4b09-93e8-bdbc945f4de3

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) :
    0 < K S ∧ K S < 1 := by
  letI : Nonempty E := hS.1.1
  let f : E → ℝ := fun i => exitRate S i / (S.q i + exitRate S i)
  have he (i : E) : 0 < exitRate S i := (hS.1.2.2.1 i).2.2.2.1
  have hq (i : E) : 0 < S.q i := (hS.1.2.2.1 i).2.2.1
  obtain ⟨i,hi⟩ : sSup (Set.range f) ∈ Set.range f :=
    (Set.range_nonempty f).csSup_mem (Set.finite_range f)
  change 0 < sSup (Set.range f) ∧ sSup (Set.range f) < 1
  rw [← hi]
  exact ⟨div_pos (he i) (add_pos (hq i) (he i)),
    (div_lt_one (add_pos (hq i) (he i))).2 (by linarith [hq i])⟩
