-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.LocBin.bound_step_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:15:30.157291+00:00
-- url     : https://prove2.me/submissions/29d503d8-0e4d-4647-8b25-aa5876a056fe

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
import Definitions.hex_73.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LocBin
open GlobalTheory.CompanionTheory.SW.GBall
namespace GlobalTheory.CompanionTheory.SW.LocBin
theorem _root_.solution {q : ℝ} (hq : 2 ≤ q) {Dp D' : ℝ} (hD' : |D' - 1| ≤ 3 / q)
    (hDp : |Dp - 1| ≤ 1 / q ^ (2 - 1) + 1 / q ^ (2 * 2 - 1)) :
    |Dp + q ^ 2 / q ^ (2 * 2) * D' - 1| ≤ 3 / q := by
  have hq0 : 0 < q := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / q := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw2 : w ≤ 1 / 2 := by
    rw [hw]; exact one_div_le_one_div_of_le (by norm_num) hq
  have e1 : 3 / q = 3 * w := by rw [hw]; ring
  have e2 : q ^ 2 / q ^ (2 * 2) = w * w := by
    rw [hw]; field_simp
  have e3 : 1 / q ^ (2 - 1) + 1 / q ^ (2 * 2 - 1) = w + w * w * w := by
    rw [hw]; norm_num; field_simp
  rw [e1] at hD' ⊢
  rw [e2]
  rw [e3] at hDp
  obtain ⟨a1, a2⟩ := abs_le.1 hD'
  obtain ⟨b1, b2⟩ := abs_le.1 hDp
  have hww : 0 < w * w := mul_pos hw0 hw0
  have c1 : w * w * D' ≤ w * w * (1 + 3 * w) := mul_le_mul_of_nonneg_left (by linarith) hww.le
  have c1' : w * w * (1 - 3 * w) ≤ w * w * D' := mul_le_mul_of_nonneg_left (by linarith) hww.le
  have c3 : w * w ≤ w * (1 / 2) := mul_le_mul_of_nonneg_left hw2 hw0.le
  have c4 : w * w * w ≤ w * w * (1 / 2) := mul_le_mul_of_nonneg_left hw2 hww.le
  rw [abs_le]
  constructor <;> nlinarith
end GlobalTheory.CompanionTheory.SW.LocBin
