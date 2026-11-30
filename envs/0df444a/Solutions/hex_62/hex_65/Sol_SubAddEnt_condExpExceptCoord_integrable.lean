-- Prove2me | solution 1 for SubAddEnt.condExpExceptCoord_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:15:32.803365+00:00
-- url     : https://prove2.me/submissions/8fa7a8ba-26f5-443b-bc52-59b1e96b8ae6

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ) :
    Integrable (condExpExceptCoord (μs := μs) i f) μˢ := by
  -- condExpExceptCoord i f x = ∫ y, f (update x i y) dμs
  -- Use Fubini: show f ∘ update is integrable on μˢ.prod μ, then apply integral_prod_left
  have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
             (μˢ.prod (μs i)) μˢ := by
    constructor
    · exact measurable_update' (a := i)
    · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
        (measurable_update' (a := i)).comp measurable_swap
      calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
            (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
            rw [Measure.prod_swap]
        _ = μˢ := map_update_prod_pi i
  have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
    hmp.integrable_comp hf_int.aestronglyMeasurable |>.mpr hf_int
  unfold condExpExceptCoord
  simpa [Pi.pow_apply] using hg_int.integral_prod_left
end SubAddEnt
