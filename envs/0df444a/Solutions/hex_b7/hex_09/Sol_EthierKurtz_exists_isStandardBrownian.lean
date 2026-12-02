-- Prove2me | solution 1 for EthierKurtz.exists_isStandardBrownian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:03:03.600405+00:00
-- url     : https://prove2.me/submissions/f5e438cd-ba3c-4891-bd17-b4da2c7ac7f3

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Theorems.hex_50.hex_61.Thm_ProbabilityTheory_isBrownianReal_brownian_avram
import Theorems.hex_f4.hex_36.Thm_ProbabilityTheory_IsPreBrownianReal_memHolder_mk_avram

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace BMX

lemma brownian_meas (t : ℝ≥0) : Measurable (brownian t) :=
  (isPreBrownianReal_preBrownian.exists_continuous_modification.choose_spec.1 t)

lemma brownian_cont (ω : ℝ≥0 → ℝ) : Continuous fun t => brownian t ω := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨U, hU, C, hC⟩ := IsPreBrownianReal.memHolder_mk_avram preBrownian
    isPreBrownianReal_preBrownian ω t (1 / 4) (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num)
  have hcont : ContinuousOn (fun s => brownian s ω) U := hC.continuousOn (by norm_num)
  exact hcont.continuousAt hU

/-- `d` independent copies of `brownian`. -/
noncomputable def W (d : ℕ) (t : ℝ≥0) (ω : Fin d → ℝ≥0 → ℝ) : EthierKurtz.SDEState d :=
  WithLp.toLp 2 fun i => brownian t (ω i)

noncomputable def Pd (d : ℕ) : Measure (Fin d → ℝ≥0 → ℝ) := Measure.pi fun _ => gaussianLimit

instance (d : ℕ) : IsProbabilityMeasure (Pd d) := by unfold Pd; infer_instance

lemma W_std (d : ℕ) : EthierKurtz.IsStandardBrownian (Pd d) (W d) := by
  refine ⟨fun t => ?_, fun ω => ?_, fun i => ?_, ?_⟩
  · unfold W
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda _ fun i => (brownian_meas t).comp (measurable_pi_apply i))
  · unfold W
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => brownian_cont (ω i))
  · have hB := isBrownianReal_brownian_avram
    have hmp : MeasurePreserving (fun ω : Fin d → ℝ≥0 → ℝ => ω i) (Pd d) gaussianLimit :=
      measurePreserving_eval (fun _ => gaussianLimit) i
    refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun ω => ?_⟩
    · have h1 := hB.hasLaw I
      have h2 : HasLaw (fun ω : Fin d → ℝ≥0 → ℝ => ω i) gaussianLimit (Pd d) :=
        ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
      exact h1.comp h2
    · exact brownian_cont (ω i)
  · have := iIndepFun_pi (μ := fun _ : Fin d => gaussianLimit)
      (X := fun _ (ω' : ℝ≥0 → ℝ) (t : ℝ≥0) => brownian t ω')
      (fun _ => (measurable_pi_lambda _ fun t => brownian_meas t).aemeasurable)
    exact this

end BMX

theorem solution (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ W : ℝ≥0 → Ω → EthierKurtz.SDEState d, EthierKurtz.IsStandardBrownian P W :=
  ⟨_, inferInstance, BMX.Pd d, inferInstance, BMX.W d, BMX.W_std d⟩
