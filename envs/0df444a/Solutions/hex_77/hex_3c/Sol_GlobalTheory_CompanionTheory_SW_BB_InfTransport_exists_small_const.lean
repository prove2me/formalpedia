-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BB.InfTransport.exists_small_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:55:11.706052+00:00
-- url     : https://prove2.me/submissions/498437b0-62a9-4bbc-a6c9-9c22e0790b57

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_3c.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoreR
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_b2.hex_19.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasisStatement
import Definitions.hex_72.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SymmetricInvertibleExistsPosdefCongruenceStatement
import Definitions.hex_42.hex_dc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_QuadraticLevelSetDensityStatement
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_d6.hex_75.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanCoordinateMeasureTransportStatement
import Definitions.hex_a1.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuplesStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_8a.hex_d1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanLocalDensityFormula
import Definitions.hex_02.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneVolumeBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Inf0 GlobalTheory.CompanionTheory.SW.BB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB GlobalTheory.CompanionTheory.SW.BB.InfTransport
namespace GlobalTheory.CompanionTheory.SW.BB.InfTransport
theorem _root_.solution (c₁ c₂ : ℝ≥0) (hc₂ : c₂ ≠ 0) {κ K ε : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K)
    (hε : 0 < ε) : ∃ ε' : ℝ, 0 < ε' ∧
      (c₁ : ℝ≥0∞) * (ENNReal.ofReal K * ENNReal.ofReal ε') ≤
        ENNReal.ofReal ε * ((c₂ : ℝ≥0∞) * ENNReal.ofReal κ) := by
  have hc₂' : (0 : ℝ) < c₂ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc₂)
  have hc₁ : (0 : ℝ) ≤ c₁ := c₁.coe_nonneg
  have ha : 0 ≤ (c₁ : ℝ) * K := mul_nonneg hc₁ hK
  have ht : 0 < ε * ((c₂ : ℝ) * κ) := by positivity
  refine ⟨ε * ((c₂ : ℝ) * κ) / ((c₁ : ℝ) * K + 1), by positivity, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂'.le,
    ← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (c₁ : ℝ) * (K * (ε * ((c₂ : ℝ) * κ) / ((c₁ : ℝ) * K + 1))) =
      ((c₁ : ℝ) * K) * (ε * ((c₂ : ℝ) * κ)) / ((c₁ : ℝ) * K + 1) := by ring
  rw [h1, div_le_iff₀ (by positivity)]
  nlinarith
end GlobalTheory.CompanionTheory.SW.BB.InfTransport
