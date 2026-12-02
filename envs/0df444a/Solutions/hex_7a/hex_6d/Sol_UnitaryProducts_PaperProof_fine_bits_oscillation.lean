-- Prove2me | solution 1 for UnitaryProducts.PaperProof.fine_bits_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:55.036064+00:00
-- url     : https://prove2.me/submissions/6eda3e96-fbe1-4cb4-bae9-26300958f631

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
public import Theorems.hex_28.hex_f8.Thm_UnitaryProducts_PaperProof_maxCellError_le
public import Theorems.hex_14.hex_b9.Thm_UnitaryProducts_PaperProof_thm_fine_steps_sup
public import Theorems.hex_83.hex_05.Thm_UnitaryProducts_PaperProof_ex_truncation_bits
public import Theorems.hex_a5.hex_80.Thm_UnitaryProducts_Paper_evolution_eqOn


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
theorem _root_.solution {H U : ℝ → 𝕄} {T ε : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (n : ℕ) (s : ℕ → ℝ) (hs : IsCheckpointPartition n s) (hε : 0 ≤ ε)
    (hosc : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ ε)
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x))) :
    ‖midpointProductOver ((truncation k).2.2.2 H) T n s - U T‖ ≤
      T * (ε + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) := by
  have hbits := ex_truncation_bits (d := d) k
  have hduhamel := thm_fine_steps_sup hT hreg hH (truncation k).1 hbits.1 n s hs
  rw [← evolution_eqOn hT hH hreg hU (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)] at hduhamel
  apply hduhamel.trans
  apply mul_le_mul_of_nonneg_left _ hT.le
  apply maxCellError_le hs _ (add_nonneg hε (by positivity))
  intro j hj x hx
  have hmid := checkpoint_midpoint_mem hs hj
  have htruncate := hbits.2 _ σ (hH _ hmid) (hsp _ hmid)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (H ((s j + s (j + 1)) / 2)) _).trans
    (add_le_add (hosc j hj x hx) htruncate)
end UnitaryProducts.PaperProof
