-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncBits_eq_sign_floor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:04.940508+00:00
-- url     : https://prove2.me/submissions/a0e51df9-71a1-4770-afee-3dc03683461c

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (k : ℕ) (x : ℝ) :
    truncBits k x = Real.sign x * ((2 : ℝ)^k)⁻¹ *
      (⌊(2 : ℝ)^k * |x|⌋ : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [truncBits, level, if_neg (not_le.mpr hx), Real.sign_of_neg hx,
      abs_of_neg hx, mul_neg, Int.floor_neg, Int.cast_neg]
    ring
  · simp [truncBits, level]
  · simp only [truncBits, level, if_pos hx.le, Real.sign_of_pos hx, abs_of_pos hx]
    ring
end UnitaryProducts.PaperProof
