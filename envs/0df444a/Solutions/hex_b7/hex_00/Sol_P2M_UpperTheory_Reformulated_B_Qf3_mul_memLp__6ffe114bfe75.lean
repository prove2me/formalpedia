-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qf3_mul_memLp__6ffe114bfe75
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:47.382275+00:00
-- url     : https://prove2.me/submissions/6161af58-70ee-4da7-9579-761538b5f234

import Mathlib
import Definitions.hex_63.hex_e5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemLp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qf3.mul_memLp
theorem _root_.solution.{u_1} :
    ∀ {X : Type u_1}
    [inst : MeasurableSpace X] {ν : MeasureTheory.Measure X} (c : X → ℝ),
    Measurable c →
      (∀ (x : X), |c x| ≤ (1 : ℝ)) →
        ∀ (f : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν)),
          MeasureTheory.MemLp (fun (x : X) ↦ (↑(c x) : ℂ) * (↑(↑f : X →ₘ[ν] ℂ) : X → ℂ) x) (2 : ENNReal) ν := by
  intro X _ ν c hc hb f
  refine MeasureTheory.MemLp.of_le (MeasureTheory.Lp.memLp f) ?_ ?_
  · exact (Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul
      (MeasureTheory.Lp.aestronglyMeasurable f)
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
end UpperTheory.Reformulated.B.Qf3.mul_memLp
