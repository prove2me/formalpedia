-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cube_weighted_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:47.685955+00:00
-- url     : https://prove2.me/submissions/328db193-6b57-4196-b232-2bda38363c68

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
public import Theorems.hex_09.hex_64.Thm_UnitaryProducts_PaperProof_cube_odd_integral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / Real.sqrt (radius w v) ^ 3) =
      ∫ v : ℝ in (-1 : ℝ)..1, 1 / Real.sqrt (radius w v) ^ 3 := by
  have hcont : Continuous (fun v : ℝ ↦ 1 / Real.sqrt (radius w v) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by unfold radius; fun_prop)).pow 3)
      (fun v ↦ pow_ne_zero _ (Real.sqrt_pos.mpr (radius_pos hw0 hw v)).ne')
  have hoddcont : Continuous (fun v : ℝ ↦ v / Real.sqrt (radius w v) ^ 3) := by
    convert continuous_id.mul hcont using 1
    ext v
    exact (mul_one_div v (Real.sqrt (radius w v) ^ 3)).symm
  simp_rw [add_div]
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
    (hoddcont.intervalIntegrable _ _),
    cube_odd_integral, add_zero]
end UnitaryProducts.PaperProof
