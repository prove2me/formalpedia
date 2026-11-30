-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentIntegrandLemmas.measurePreserving_scl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:17.591049+00:00
-- url     : https://prove2.me/submissions/0e908260-60c7-483b-9540-95ea89ab491c

import Mathlib
import Definitions.hex_7c.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
import Theorems.hex_1f.hex_5c.Thm_UpperTheory_Esk_UnipotentIntegrandLemmas_map_mul_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentIntegrandLemmas
namespace UpperTheory.Esk.UnipotentIntegrandLemmas
theorem _root_.solution (t : ℝ) (ht : t ≠ 0) : MeasurePreserving (scl t ht) nu1 nu1 := by
  have hm : Measurable (scl t ht) := by
    show Measurable fun y : Y1 => (⟨t * y.1, mul_ne_zero ht y.2⟩ : Y1)
    exact Measurable.subtype_mk ((measurable_const_mul t).comp measurable_subtype_coe)
  refine ⟨hm, ?_⟩
  have hv : Measure.map Subtype.val (Measure.map (scl t ht) nu1) = Measure.map Subtype.val nu1 := by
    rw [Measure.map_map measurableEmbedding_val.measurable hm]
    have hcomp : Subtype.val ∘ scl t ht = (fun x : ℝ => t * x) ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul t) measurableEmbedding_val.measurable,
      map_val_inverse_abs_density_eq, map_mul_rho t ht]
  rw [← measurableEmbedding_val.comap_map (Measure.map (scl t ht) nu1), hv,
    measurableEmbedding_val.comap_map]
end UpperTheory.Esk.UnipotentIntegrandLemmas
