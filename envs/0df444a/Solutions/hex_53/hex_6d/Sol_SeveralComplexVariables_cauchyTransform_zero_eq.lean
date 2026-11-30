-- Prove2me | solution 1 for SeveralComplexVariables.cauchyTransform_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:39.756059+00:00
-- url     : https://prove2.me/submissions/21b2af21-808a-4f04-900d-a440a62ad616

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_18.hex_66.Thm_SeveralComplexVariables_polydisc_cauchyWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


attribute [local simp] SeveralComplexVariables.count_multiIndexList

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E} {c w : Fin d → ℂ} {R : Fin d → ℝ}
    (hR : ∀ i, 0 < R i) (hw : w ∈ polydiscWithRadii c R)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) : cauchyTransform f c R 0 w = f w := by
  simpa [cauchyTransform, cauchyKernel] using polydisc_cauchyWithRadii hR
    (fun i => by simpa [dist_eq_norm] using mem_polydiscWithRadii.mp hw i) hfc hfa
end SeveralComplexVariables
