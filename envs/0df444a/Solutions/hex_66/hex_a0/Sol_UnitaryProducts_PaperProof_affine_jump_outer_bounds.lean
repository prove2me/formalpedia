-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_jump_outer_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:17:28.680206+00:00
-- url     : https://prove2.me/submissions/766a0198-b858-4f3d-9481-7fe0bdcf989e

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_60.hex_11.Thm_UnitaryProducts_PaperProof_affine_jump_three_norms
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_fb.hex_e5.Thm_UnitaryProducts_norm_frameOp_le
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues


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
theorem _root_.solution [NeZero d] {A B Da Db Ea Eb : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      frameBound w * (‖Db - Eb‖ + ‖Ea - Da‖) + ‖frameOp B Eb - frameOp A Ea‖ := by
  have hca := norm_sub_smul_one_le_of_eigenvalues hA hw0 (eigen_interval hA hAw)
  have hcb := norm_sub_smul_one_le_of_eigenvalues hB hw0 (eigen_interval hB hBw)
  have hright := norm_frameOp_le (D := Db - Eb) hw hcb
  have hleft := norm_frameOp_le (D := Ea - Da) hw hca
  exact (affine_jump_three_norms A B Da Db Ea Eb).trans
    ((add_le_add (add_le_add hright le_rfl) hleft).trans_eq (by ring))
end UnitaryProducts.PaperProof
