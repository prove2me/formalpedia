-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_mesh_integral_via_ftc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:58.576162+00:00
-- url     : https://prove2.me/submissions/83acdb71-9c41-440b-a59c-7c1601e394d1

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Theorems.hex_eb.hex_17.Thm_UnitaryProducts_PaperProof_unified_mesh_norm_eq_integrals
public import Theorems.hex_31.hex_95.Thm_UnitaryProducts_PaperProof_unified_mesh_norm_integrals_le

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {F : ℝ → E} {g : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F J)
    (hbound : ∀ s ∈ J, ‖derivWithin F J s‖ ≤ g s)
    (hi : IntervalIntegrable g volume 0 1) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.range T, ‖F (((j : ℝ) + 1) / T) - F (j / T)‖) ≤
      ∫ s in (0 : ℝ)..1, g s := by
  have hc : ContinuousOn (fun s ↦ ‖derivWithin F J s‖) J :=
    (hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have hiF := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [unified_mesh_norm_eq_integrals hF hT]
  exact (unified_mesh_norm_integrals_le hF hT).trans
    (intervalIntegral.integral_mono_on (μ := volume) zero_le_one hiF hi hbound)
end UnitaryProducts.PaperProof
