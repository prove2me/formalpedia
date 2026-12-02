-- Prove2me | solution 1 for UnitaryProducts.PaperProof.oscillation_inverse_time_count_rounding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:39.793982+00:00
-- url     : https://prove2.me/submissions/4881d920-30e1-4feb-8fa5-51ea385595f5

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
public import Theorems.hex_67.hex_e6.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_count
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
theorem _root_.solution {T c L : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hL : 0 ≤ L) :
    let n := max 1 ⌈L * T ^ 2 / (2 * c)⌉₊
    max 1 (L / (2 * (c / T ^ 2))) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ 1 + L * T ^ 2 / (2 * c) := by
  intro n
  have ha : 0 ≤ L * T ^ 2 / (2 * c) := by positivity
  constructor
  · rw [oscillation_inverse_time_count hT hc]
    exact max_le (by exact_mod_cast (le_max_left _ _ : 1 ≤ n))
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _ : ⌈L * T ^ 2 / (2 * c)⌉₊ ≤ n)))
  · dsimp only [n]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one ha])
end UnitaryProducts.PaperProof
