-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_variation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:08.090175+00:00
-- url     : https://prove2.me/submissions/bfb390ae-8126-4b3f-b9cb-294ce67bb692

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_61.hex_69.Thm_UnitaryProducts_Prose_frameOp_change_split
public import Theorems.hex_ab.hex_16.Thm_UnitaryProducts_Prose_frameOp_split_norm_bound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hwa : ∀ p q, |(hH a ha).eigenvalues p - (hH a ha).eigenvalues q| ≤ w)
    (hwb : ∀ p q, |(hH b hb).eigenvalues p - (hH b hb).eigenvalues q| ≤ w) :
    ‖frameOp (H b) (Hd b) - frameOp (H a) (Hd a)‖ ≤
      (frameBound w * M + 2 * frameLip w * L ^ 2) * |b - a| := by
  have hsplit : ‖frameOp (H b) (Hd b) - frameOp (H a) (Hd a)‖ ≤
      frameBound w * ‖Hd b - Hd a‖ + 2 * frameLip w * ‖H b - H a‖ * ‖Hd a‖ := by
    rcases Nat.eq_zero_or_pos d with rfl | hdim
    · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
      simp only [hz, norm_zero, mul_zero, add_zero, le_refl]
    · letI : NeZero d := ⟨hdim.ne'⟩
      have hca := norm_sub_smul_one_le_of_eigenvalues (hH a ha) hw₀ (eigen_interval (hH a ha) hwa)
      have hcb := norm_sub_smul_one_le_of_eigenvalues (hH b hb) hw₀ (eigen_interval (hH b hb) hwb)
      exact (Prose.frameOp_change_split (H a) (H b) (Hd a) (Hd b)).trans
        (Prose.frameOp_split_norm_bound hw hca hcb)
  have hHdiff := norm_sub_le_of_derivWithin_le hd hbd a ha b hb
  have hL : 0 ≤ L := (norm_nonneg _).trans (hbd a ha)
  have hN := frameBound_nonneg hw₀
  have hN' := frameLip_nonneg hw₀
  apply hsplit.trans
  calc
    _ ≤ frameBound w * (M * |b-a|) + 2 * frameLip w * (L * |b-a|) * L :=
      add_le_add (mul_le_mul_of_nonneg_left (hl a ha b hb) hN)
        (mul_le_mul (mul_le_mul_of_nonneg_left hHdiff (by positivity)) (hbd a ha)
          (norm_nonneg _) (by positivity))
    _ = _ := by ring
end UnitaryProducts.PaperProof
