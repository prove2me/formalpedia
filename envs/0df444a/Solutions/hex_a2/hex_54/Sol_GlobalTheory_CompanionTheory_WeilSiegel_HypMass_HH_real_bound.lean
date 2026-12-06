-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:34.51178+00:00
-- url     : https://prove2.me/submissions/e62b0d98-0a85-48f3-940f-99a97c222ab0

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
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution {x y p Z₁ Z₂ e : ℝ} (hy : y = p * Z₂) (hp : 0 ≤ p) (h1 : 1 ≤ Z₁) (h1' : Z₁ ≤ 1 + e)
    (h2 : 1 ≤ Z₂) (h2' : Z₂ ≤ 1 + e) (he : e ≤ 1) (hy1 : |y - 1| ≤ 1) :
    |x * p * Z₁ - 1| ≤ 4 * |x - 1| + 2 * e + |y - 1| := by
  have hy2 : y ≤ 2 := by linarith [(abs_le.1 hy1).2]
  have hp2 : p ≤ 2 := by nlinarith
  have hZ : Z₁ ≤ 2 := by linarith
  have e1 : x * p * Z₁ - 1 = (x - 1) * (p * Z₁) + p * (Z₁ - Z₂) + (y - 1) := by rw [hy]; ring
  have b1 : |(x - 1) * (p * Z₁)| ≤ 4 * |x - 1| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p * Z₁), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith
  have b2 : |p * (Z₁ - Z₂)| ≤ 2 * e := by
    rw [abs_mul, abs_of_nonneg hp]
    have : |Z₁ - Z₂| ≤ e := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul hp2 this (abs_nonneg _) (by norm_num)
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) le_rfl)
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
