-- Prove2me | solution 1 for SeveralComplexVariables.continuousOn_cauchyKernel_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:40:44.548966+00:00
-- url     : https://prove2.me/submissions/0db07d24-9e79-4c90-8ddf-bcc983593897

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_19.hex_9f.Thm_SeveralComplexVariables_cauchyKernel_ne_zero_on_torusWithRadii
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_b8.hex_64.Thm_SeveralComplexVariables_continuous_torusMapWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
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
theorem _root_.solution {c : Fin d → ℂ} {R : Fin d → ℝ}
    (hR : ∀ i, 0 < R i) (m : Fin d → ℕ) :
    ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℝ) =>
      cauchyKernel m p.1 (torusMap c R p.2)) (polydiscWithRadii c R ×ˢ univ) := by
  apply continuousOn_finsetProd
  intro i hi
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀
  · exact ((((continuous_apply i).comp (continuous_torusMapWithRadii c R)).comp
      continuous_snd).sub ((continuous_apply i).comp continuous_fst)).continuousOn
  · intro p hp
    exact sub_ne_zero.mpr (cauchyKernel_ne_zero_on_torusWithRadii hR
      (by simpa [dist_eq_norm] using mem_polydiscWithRadii.mp hp.1 i))
end SeveralComplexVariables
