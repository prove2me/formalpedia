-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_cell_midpoint_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:36.786163+00:00
-- url     : https://prove2.me/submissions/e825c291-7761-4027-b5c6-4cf09115882a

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
theorem _root_.solution (n j : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) :
    |x - ((j : ℝ) / n + ((j + 1 : ℕ) : ℝ) / n) / 2| ≤ 1 / (2 * n) := by
  have he : ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n := by push_cast; ring
  rw [show 1 / (2 * (n : ℝ)) = (1 / n) / 2 by ring, abs_sub_le_iff]
  constructor <;> linarith [hx.1, hx.2]
end UnitaryProducts.PaperProof
