-- Prove2me | solution 1 for UnitaryProducts.PaperProof.introthm_fine_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:43.177411+00:00
-- url     : https://prove2.me/submissions/6aeca5ff-9cfe-4827-a9b3-1238ac34217c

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
public import Theorems.hex_c9.hex_b7.Thm_UnitaryProducts_PaperProof_exists_oscillation_partition
public import Theorems.hex_7a.hex_6d.Thm_UnitaryProducts_PaperProof_fine_bits_oscillation
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_d1.hex_06.Thm_UnitaryProducts_Paper_midpointProductOver_eq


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
theorem _root_.solution {H : ℝ → 𝕄} {T ε : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hε : 0 < ε)
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x))) :
    (∃ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s ∧
      HasMidpointOscillation H n s ε) ∧
    ∀ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s →
      HasMidpointOscillation H n s ε →
      let W := midpointProductOver ((truncation k).2.2.2 H) T n s
      W = pieceProduct (scheduleDuration (fun j ↦ T * s j) n)
        (fun j ↦ (truncation k).2.2.2 H ((s j + s (j + 1)) / 2)) n ∧
      ‖W - evolution H T T‖ ≤ T * (ε + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) := by
  have hU := evolution_spec hT hH hreg
  obtain ⟨n, s, hs, _, _, ho⟩ := exists_oscillation_partition hreg hε
  exact ⟨⟨n, s, hs, ho⟩, fun m t ht hosc ↦ ⟨midpointProductOver_eq _ T m t,
    fine_bits_oscillation hT hreg hH hU m t ht hε.le hosc k σ hsp⟩⟩
end UnitaryProducts.PaperProof
