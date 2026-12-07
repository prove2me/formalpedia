-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.occupation_measurable_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:56:16.959063+00:00
-- url     : https://prove2.me/submissions/c0bd01f8-18be-401c-99ad-8a5020056ecb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_a6.hex_38.Thm_Kyprianou_Ch10_Lamperti_process_joint_measurable_of_right_continuous
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Node M2.2: measurability of the occupation clock in the path variable,
from joint measurability of the coordinate process. The clock is a lintegral
over `s ∈ Icc 0 t` of the process at `toNNReal s`; joint measurability plus
Tonelli (`measurable_lintegral_prod_right`) gives measurability in `ω`. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) →
      ∀ t : Kyprianou.Ch10.Time,
        Measurable (fun ω : Ω => Kyprianou.Ch10.Clock.occupation Y.process ω t) := by
  intro Ω _ Y hjoint t
  have hswap : Measurable (fun p : Ω × ℝ =>
      Y.process (Real.toNNReal p.2) p.1) :=
    hjoint.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have h := Measurable.lintegral_prod_right
    (ν := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (t : ℝ)))
    (f := fun ω (s : ℝ) => Y.process (Real.toNNReal s) ω) hswap
  exact h
