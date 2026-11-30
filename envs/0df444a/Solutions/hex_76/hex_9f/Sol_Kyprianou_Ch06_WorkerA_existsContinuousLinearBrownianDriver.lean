-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.existsContinuousLinearBrownianDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:17:16.372215+00:00
-- url     : https://prove2.me/submissions/1c133a53-12b5-4257-b8a8-76e28a363f26

import Theorems.hex_50.hex_61.Thm_ProbabilityTheory_isBrownianReal_brownian_avram
import Theorems.hex_f4.hex_36.Thm_ProbabilityTheory_IsPreBrownianReal_memHolder_mk_avram
import Theorems.hex_32.hex_94.Thm_Kyprianou_Ch01_isBrownianReal_toStrictLevyProcess
import Theorems.hex_aa.hex_fe.Thm_Kyprianou_Ch01_strictBrownian_zeroGaussianCharFun
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The continuous canonical Brownian modification supplies the precise Chapter 1 Brownian interface. -/
theorem solution :
    ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ B : NNReal → Omega → Real,
          Kyprianou.Ch01.IsLinearBrownian P B 1 0 ∧
          (∀ t, Measurable (B t)) ∧
          (∀ w, Continuous (fun t => B t w)) := by
  let B (t : NNReal) (w : NNReal → Real) := brownian t w - brownian 0 w
  have hB := ProbabilityTheory.isBrownianReal_brownian_avram
  have hm (t : NNReal) : Measurable (brownian t) :=
    ProbabilityTheory.isPreBrownianReal_preBrownian.exists_continuous_modification.choose_spec.1 t
  have hc (w : NNReal → Real) : Continuous (fun t => brownian t w) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨U,hU,C,hH⟩ :=
      ProbabilityTheory.IsPreBrownianReal.memHolder_mk_avram _
        ProbabilityTheory.isPreBrownianReal_preBrownian w t (1/4) (by norm_num) (by norm_num)
    exact (hH.continuousOn (by norm_num)).continuousAt hU
  have hcont (w : NNReal → Real) : Continuous (fun t => B t w) := (hc w).sub continuous_const
  refine ⟨NNReal → Real,inferInstance,gaussianLimit,inferInstance,B,?_,?_,hcont⟩
  · refine ⟨Kyprianou.Ch01.isBrownianReal_toStrictLevyProcess gaussianLimit brownian hB,
      Eventually.of_forall hcont,?_⟩
    intro t xi
    rw [show charFun (gaussianLimit.map (B t)) xi =
      charFun (gaussianLimit.map (fun w => brownian t w - brownian 0 w)) xi from rfl,
      Kyprianou.Ch01.strictBrownian_zeroGaussianCharFun gaussianLimit brownian hB]
    congr 1
    push_cast
    ring
  · exact fun t => (hm t).sub (hm 0)
