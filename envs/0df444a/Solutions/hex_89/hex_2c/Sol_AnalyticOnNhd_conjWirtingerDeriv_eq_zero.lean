-- Prove2me | solution 1 for AnalyticOnNhd.conjWirtingerDeriv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:12:46.938755+00:00
-- url     : https://prove2.me/submissions/fcc05392-8363-4b91-876d-60636a96d6c2

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
public import Theorems.hex_99.hex_a3.Thm_SeveralComplexVariables_analyticOnNhd_iff_differentiableAt_real_cauchyRiemann
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
namespace _root_.AnalyticOnNhd
theorem _root_.solution {U : Set (ι → ℂ)}
    {f : (ι → ℂ) → F} (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    {z : ι → ℂ} (hz : z ∈ U) (i : ι) : conjWirtingerDeriv i f z = 0 := by
  have hCR := (analyticOnNhd_iff_differentiableAt_real_cauchyRiemann hU).mp hf |>.2 z hz i
  simp [conjWirtingerDeriv, hCR, smul_smul]
end _root_.AnalyticOnNhd
end SeveralComplexVariables
