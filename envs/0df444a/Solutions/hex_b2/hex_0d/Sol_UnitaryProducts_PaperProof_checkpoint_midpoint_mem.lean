-- Prove2me | solution 1 for UnitaryProducts.PaperProof.checkpoint_midpoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:25:08.14716+00:00
-- url     : https://prove2.me/submissions/4e68d541-b347-4a6d-a595-d119404b66c9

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
theorem _root_.solution {n : ℕ} {s : ℕ → ℝ}
    (hs : IsCheckpointPartition n s) {j : ℕ} (hj : j < n) :
    (s j + s (j + 1)) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h0 := hs.2.1 ▸ hs.1 (Nat.zero_le j)
  have h1 := hs.2.2 ▸ hs.1 (Nat.succ_le_of_lt hj)
  have h2 := hs.1 (Nat.le_succ j)
  constructor <;> linarith
end UnitaryProducts.PaperProof
