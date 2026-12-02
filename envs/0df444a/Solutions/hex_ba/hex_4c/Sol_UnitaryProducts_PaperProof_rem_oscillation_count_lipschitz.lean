-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rem_oscillation_count_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:25.487893+00:00
-- url     : https://prove2.me/submissions/84e04ee6-f768-4d66-82f4-49f970e040cf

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
public import Theorems.hex_b2.hex_0d.Thm_UnitaryProducts_PaperProof_checkpoint_midpoint_mem
public import Theorems.hex_ab.hex_bb.Thm_UnitaryProducts_PaperProof_uniform_cell_midpoint_distance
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
theorem _root_.solution {H : ℝ → 𝕄}
   {L ε : ℝ}
    (hε : 0 < ε)
   (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖H x - H y‖ ≤ L * |x - y|)
   (n : ℕ)
   (hn : max 1 (L / (2 * ε)) ≤ (n : ℝ)) :
    let s := fun j : ℕ ↦ (j : ℝ) / n
    IsCheckpointPartition n s ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ L / (2 * n)) ∧
      L / (2 * n) ≤ ε := by
  -- At x = 1 and y = 0, the Lipschitz hypothesis bounds a nonnegative norm by L.
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hLip 1 (by norm_num) 0 (by norm_num))
  intro s
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn)
  have hs : IsCheckpointPartition n s := by
    refine ⟨fun i j hij ↦ ?_, by simp [s], by simp [s, ne_of_gt hn0]⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hn0.le
  refine ⟨hs, ?_, ?_⟩
  · intro j hj x hx
    have hx0 := hs.2.1 ▸ hs.1 (Nat.zero_le j)
    have hx1 := hs.2.2 ▸ hs.1 (Nat.succ_le_of_lt hj)
    calc
      _ ≤ L * |x - (s j + s (j + 1)) / 2| :=
        hLip x ⟨hx0.trans hx.1.le, hx.2.le.trans hx1⟩ _ (checkpoint_midpoint_mem hs hj)
      _ ≤ L * (1 / (2 * n)) :=
        mul_le_mul_of_nonneg_left (uniform_cell_midpoint_distance n j hx) hL
      _ = _ := by ring
  · have hcount : L / (2 * ε) ≤ (n : ℝ) := (le_max_right _ _).trans hn
    have hscaled : L ≤ (n : ℝ) * (2 * ε) :=
      (div_le_iff₀ (mul_pos two_pos hε)).mp hcount
    -- Clear the positive denominator 2n; the chosen threshold gives the error budget.
    apply (div_le_iff₀ (mul_pos two_pos hn0)).mpr
    linarith
end UnitaryProducts.PaperProof
