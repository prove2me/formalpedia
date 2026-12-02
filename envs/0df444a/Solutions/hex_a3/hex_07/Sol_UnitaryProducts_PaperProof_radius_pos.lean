-- Prove2me | solution 1 for UnitaryProducts.PaperProof.radius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:18:54.923618+00:00
-- url     : https://prove2.me/submissions/2092bc45-1c0e-4802-9dcc-a821e3586574

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    0 < radius w v := by
  have hc : 0 < Real.cos (w / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
end UnitaryProducts.PaperProof
