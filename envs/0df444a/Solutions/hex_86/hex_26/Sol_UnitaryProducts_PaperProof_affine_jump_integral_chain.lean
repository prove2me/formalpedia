-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_jump_integral_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:43.666765+00:00
-- url     : https://prove2.me/submissions/b1b886bc-c69b-42b2-888f-07f370e01e22

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_66.hex_a0.Thm_UnitaryProducts_PaperProof_affine_jump_outer_bounds
public import Theorems.hex_97.hex_59.Thm_UnitaryProducts_PaperProof_unified_increment_integral_via_ftc
public import Theorems.hex_42.hex_ca.Thm_UnitaryProducts_PaperProof_unified_increment_norm_integral_chain


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω D : ℝ → 𝕄} {Da Db : 𝕄}
    (hΩ : ∀ s ∈ J, (Ω s).IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ J) p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hF : ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (D s)) J)
    {g : ℝ → ℝ}
    (hbound : ∀ s ∈ J, ‖derivWithin (fun t ↦ frameOp (Ω t) (D t)) J s‖ ≤ g s)
    (hi : IntervalIntegrable g volume 0 1) :
    ‖frameOp (Ω 1) Db - frameOp (Ω 0) Da‖ ≤
      frameBound w * (‖Db - D 1‖ + ‖D 0 - Da‖) +
        ∫ s in (0 : ℝ)..1, ‖derivWithin (fun t ↦ frameOp (Ω t) (D t)) J s‖ ∧
    ‖frameOp (Ω 1) Db - frameOp (Ω 0) Da‖ ≤
      frameBound w * (‖Db - D 1‖ + ‖D 0 - Da‖) + ∫ s in (0 : ℝ)..1, g s := by
  have h0 : (0 : ℝ) ∈ J := by norm_num
  have h1 : (1 : ℝ) ∈ J := by norm_num
  have hout := affine_jump_outer_bounds (Da := Da) (Db := Db) (Ea := D 0) (Eb := D 1)
    (hΩ 0 h0) (hΩ 1 h1) hw0 hw (hwidth 0 h0) (hwidth 1 h1)
  have hnorm := unified_increment_norm_integral_chain hF h0 h1 zero_le_one
  have hmajor := unified_increment_integral_via_ftc hF hbound hi h0 h1 zero_le_one
  exact ⟨hout.trans (add_le_add le_rfl (hnorm.1.le.trans hnorm.2)),
    hout.trans (add_le_add le_rfl hmajor)⟩
end UnitaryProducts.PaperProof
