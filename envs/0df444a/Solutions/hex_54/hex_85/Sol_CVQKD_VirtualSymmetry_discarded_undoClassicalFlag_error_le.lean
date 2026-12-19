-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.discarded_undoClassicalFlag_error_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:51.524817+00:00
-- url     : https://prove2.me/submissions/ff8eef12-a78b-4833-8c56-5a5929f63e26

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_3e.hex_31.Thm_CVQKD_TraceClass_HermitianTC_diagonalAssembly_of_flagDiagonal
import Theorems.hex_1b.hex_01.Thm_CVQKD_TraceClass_HermitianTC_diagonalBlock_norm_sub_le

noncomputable section

section
/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem aestronglyMeasurable_undoFlag (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.prod volume)) :
    AEStronglyMeasurable (undoFlag n U f) (volume.prod volume) := by
  unfold undoFlag diagonalAssembly
  apply Finset.univ.aestronglyMeasurable_fun_sum
  intro j _
  have h := (sandwichCLM (TraceClass.insert j)).continuous.comp_aestronglyMeasurable
    ((hf j).comp_measurePreserving (recordAction_measurePreserving n (U j)))
  have he : (fun z => sandwichCLM (TraceClass.insert j) (f j (recordAction n (U j) z))) =
      (fun z => sandwichMap (TraceClass.insert j) (f j (recordAction n (U j) z))) := rfl
  simp only [Function.comp_apply] at h
  rw [he] at h
  exact h

private theorem integral_undoFlag_norm (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => ‖f j z‖) (volume.prod volume)) :
    (∫ z, ‖undoFlag n U f z‖ ∂volume.prod volume) =
      ∑ j, ∫ z, ‖f j z‖ ∂volume.prod volume := by
  simp only [undoFlag_norm]
  have hj (j : J) : Integrable (fun z => ‖f j (recordAction n (U j) z)‖)
      (volume.prod volume) :=
    (recordAction_measurePreserving n (U j)).integrable_comp_of_integrable (hf j)
  rw [integral_finsetSum Finset.univ (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (recordAction_measurePreserving n (U j)).integral_comp' (fun z => ‖f j z‖)

/-- Exact preservation of the integrated UNHALVED trace norm, with X and Y
both present. The finite flag contributes no coefficient. -/
private theorem undoFlag_error_integral (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    (∫ z, ‖undoFlag n U f z - undoFlag n U g z‖ ∂volume.prod volume) =
      ∫ z, ‖flaggedField f z - flaggedField g z‖ ∂volume.prod volume := by
  simp_rw [← undoFlag_sub, ← flaggedField_sub]
  rw [integral_undoFlag_norm n U _ hfg, integral_flaggedField_norm _ _ hfg]

private theorem discarded_undoFlag_error_integrable (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.prod volume))
    (hg : ∀ j, AEStronglyMeasurable (g j) (volume.prod volume))
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    Integrable (fun z => ‖discardFlag (undoFlag n U f z) - discardFlag (undoFlag n U g z)‖)
      (volume.prod volume) := by
  apply (integrable_undoFlag_error n U f g hfg).mono'
  · exact ((discardFlagCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_undoFlag n U f hf)).sub
      (discardFlagCLM.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_undoFlag n U g hg))).norm
  · exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        discardFlag_error_le (undoFlag n U f z) (undoFlag n U g z))

/-- Discarding after undoing contracts the same full-record integrated error. -/
private theorem discarded_undoFlag_error_le (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.prod volume))
    (hg : ∀ j, AEStronglyMeasurable (g j) (volume.prod volume))
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    (∫ z, ‖discardFlag (undoFlag n U f z) - discardFlag (undoFlag n U g z)‖
      ∂volume.prod volume) ≤
      ∫ z, ‖flaggedField f z - flaggedField g z‖ ∂volume.prod volume := by
  rw [← undoFlag_error_integral n U f g hfg]
  apply integral_mono (discarded_undoFlag_error_integrable n U f g hf hg hfg)
    (integrable_undoFlag_error n U f g hfg)
  intro z
  exact discardFlag_error_le _ _

private theorem integrable_diagonalBlock_error {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (F G : Z → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (hFG : Integrable (fun z => ‖F z - G z‖) μ) (j : J) :
    Integrable (fun z => ‖diagonalBlock j (F z) - diagonalBlock j (G z)‖) μ := by
  apply hFG.mono'
  · exact (((diagonalBlock j).continuous.comp_aestronglyMeasurable hF).sub
      ((diagonalBlock j).continuous.comp_aestronglyMeasurable hG)).norm
  · exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        diagonalBlock_norm_sub_le j (F z) (G z))
end CVQKD.VirtualSymmetry
end

/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ)
    (U : J → CVQKD.Invariant.ModeUnitary n)
    (F G : Outcome n × Outcome n → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F (volume.prod volume))
    (hG : AEStronglyMeasurable G (volume.prod volume))
    (hFG : Integrable (fun z => ‖F z - G z‖) (volume.prod volume))
    (hcF : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (F z)))
    (hcG : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (G z))) :
    (∫ z, ‖discardFlag (undoClassicalFlag n U F z) - discardFlag (undoClassicalFlag n U G z)‖
      ∂volume.prod volume) ≤ ∫ z, ‖F z - G z‖ ∂volume.prod volume := by
  have h := discarded_undoFlag_error_le n U (fun j z => diagonalBlock j (F z))
    (fun j z => diagonalBlock j (G z))
    (fun j => (diagonalBlock j).continuous.comp_aestronglyMeasurable hF)
    (fun j => (diagonalBlock j).continuous.comp_aestronglyMeasurable hG)
    (integrable_diagonalBlock_error _ F G hF hG hFG)
  apply h.trans_eq
  apply integral_congr_ae
  filter_upwards [hcF, hcG] with z hzF hzG
  change ‖diagonalAssembly (fun j => diagonalBlock j (F z)) -
    diagonalAssembly (fun j => diagonalBlock j (G z))‖ = _
  rw [diagonalAssembly_of_flagDiagonal _ hzF, diagonalAssembly_of_flagDiagonal _ hzG]
