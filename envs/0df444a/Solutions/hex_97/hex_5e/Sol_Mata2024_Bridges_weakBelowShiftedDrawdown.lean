-- Prove2me | solution 1 for Mata2024.Bridges.weakBelowShiftedDrawdown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:09:01.973228+00:00
-- url     : https://prove2.me/submissions/d9e20f7d-2b1b-4de0-bc57-842c45c6ffed

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y D : ℝ≥0→Ω→ℝ) (T : Ω→WithTop ℝ≥0) (a : ℝ)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω = a-D t ω)
    (hT : ∀ᵐ ω ∂P, T ω = sInf {t : WithTop ℝ≥0 |
        ∃ s : ℝ≥0, a ≤ D s ω ∧ t = (s : WithTop ℝ≥0)}) :
    ∀ᵐ ω ∂P, (∀ t, Y t ω = a-D t ω) ∧ weakBelow Y 0 ω = T ω := by
  filter_upwards [hY,hT] with ω hy ht
  refine ⟨hy,?_⟩
  rw [ht,weakBelow]
  congr 1
  ext s
  simp only [mem_setOf_eq,hy,sub_nonpos]
