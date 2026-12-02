-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jump_average_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:12.777402+00:00
-- url     : https://prove2.me/submissions/21eca8bc-f63d-405b-9c22-07624abcc7bc

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
omit [CompleteSpace E]
namespace UnitaryProducts.PaperProof
theorem _root_.solution {f : ℝ → E} {a b L : ℝ} (hab : a < b)
    (hbound : ∀ s ∈ Icc a b, ‖f s‖ ≤ L) :
    ‖(1 / (b - a)) • (∫ s in a..b, f s)‖ ≤ L := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  rw [norm_smul_of_nonneg (by positivity)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs ↦ hbound s (by rw [uIoc_of_le hab.le] at hs; exact ⟨hs.1.le, hs.2⟩))
  have h := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / (b - a))
  rw [abs_of_pos hlen] at h
  exact h.trans_eq (by field_simp)
end UnitaryProducts.PaperProof
