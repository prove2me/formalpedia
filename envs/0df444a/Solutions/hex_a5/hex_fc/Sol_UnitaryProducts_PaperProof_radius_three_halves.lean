-- Prove2me | solution 1 for UnitaryProducts.PaperProof.radius_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:02.590836+00:00
-- url     : https://prove2.me/submissions/ec892bd1-6b80-4a5e-aa28-1785f133f982

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    (radius w v) ^ (3 / 2 : ℝ) = Real.sqrt (radius w v) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (radius_pos hw0 hw v).le]
  congr 1
  norm_num
end UnitaryProducts.PaperProof
