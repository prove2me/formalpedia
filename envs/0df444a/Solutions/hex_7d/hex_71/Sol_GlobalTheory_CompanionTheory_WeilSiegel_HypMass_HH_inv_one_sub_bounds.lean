-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH.inv_one_sub_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:55.324575+00:00
-- url     : https://prove2.me/submissions/258d4744-3671-4dab-be91-9a249bda9dc1

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_d7.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientInductionLeftStatement
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeriesStatement
import Definitions.hex_f4.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorsContentDecompositionStatement
import Definitions.hex_3a.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIsotropicOrbitOfE0Statement
import Definitions.hex_26.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingLatticeMeasureStatement
import Definitions.hex_2f.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolumeStatement
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasureStatement
import Definitions.hex_12.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficientStatement
import Definitions.hex_16.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_InvOneSubBounds
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
theorem _root_.solution {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    1 ≤ (1 - u)⁻¹ ∧ (1 - u)⁻¹ ≤ 1 + 4 * u ∧ 1 ≤ ((1 - u)⁻¹) ^ 2 ∧ ((1 - u)⁻¹) ^ 2 ≤ 1 + 4 * u := by
  have hp : 0 < 1 - u := by linarith
  have hw : 1 ≤ (1 - u)⁻¹ := (one_le_inv₀ hp).2 (by linarith)
  refine ⟨hw, ?_, one_le_pow₀ hw, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  · rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg h0 (sub_nonneg.2 h1)]
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
