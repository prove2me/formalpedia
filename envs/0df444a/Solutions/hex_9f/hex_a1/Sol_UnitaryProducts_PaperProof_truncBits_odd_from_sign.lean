-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncBits_odd_from_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:51.617873+00:00
-- url     : https://prove2.me/submissions/85159776-4007-4655-b744-f4f7eaead9aa

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_94.hex_4c.Thm_UnitaryProducts_PaperProof_truncBits_eq_sign_floor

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
theorem _root_.solution (k : ℕ) : Function.Odd (truncBits k) := by
  intro x
  rw [truncBits_eq_sign_floor, truncBits_eq_sign_floor, Real.sign_neg, abs_neg]
  ring
end UnitaryProducts.PaperProof
