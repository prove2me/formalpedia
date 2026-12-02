-- Prove2me | solution 1 for UnitaryProducts.PaperProof.checkpointPartition_constant_extension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:39.903067+00:00
-- url     : https://prove2.me/submissions/efe8ae68-f5e6-431f-872d-070a29686a68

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
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ i ≤ n, ∀ j ≤ n, i ≤ j → s i ≤ s j) (h0 : s 0 = 0) (hn : s n = 1) :
    IsCheckpointPartition n (fun j ↦ s (min j n)) ∧
      ∀ j ≤ n, s (min j n) = s j := by
  refine ⟨⟨?_, by simpa using h0, by simpa using hn⟩, ?_⟩
  · intro i j hij
    exact hs _ (min_le_right _ _) _ (min_le_right _ _) (min_le_min_right _ hij)
  · intro j hj
    rw [min_eq_left hj]
end UnitaryProducts.PaperProof
