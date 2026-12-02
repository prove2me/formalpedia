-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cellError_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:11.921813+00:00
-- url     : https://prove2.me/submissions/682cc41a-e3e9-4868-badf-753fa17f15b9

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} (hreg : IsRegulated H 0 1)
    {n : ℕ} {s : ℕ → ℝ} (hs : IsCheckpointPartition n s) (G : ℕ → 𝕄)
    (j : Fin n) :
    BddAbove (insert 0 ((fun x ↦ ‖H x - G j‖) '' Ioo (s j) (s (j + 1)))) := by
  obtain ⟨B, hB0, hB⟩ := hreg.exists_norm_le zero_le_one
  refine ⟨B + ‖G j‖, ?_⟩
  rintro z (rfl | ⟨x, hx, rfl⟩)
  · positivity
  · have hx0 := hs.2.1 ▸ hs.1 (Nat.zero_le (j : ℕ))
    have hx1 := hs.2.2 ▸ hs.1 (Nat.succ_le_of_lt j.isLt)
    have hnorm : ‖H x‖ ≤ B := hB x ⟨hx0.trans hx.1.le, hx.2.le.trans hx1⟩
    exact (norm_sub_le (H x) (G j)).trans (add_le_add hnorm le_rfl)
end UnitaryProducts.PaperProof
