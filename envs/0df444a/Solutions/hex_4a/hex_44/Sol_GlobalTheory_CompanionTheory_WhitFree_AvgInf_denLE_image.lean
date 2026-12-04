-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.denLE_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:05.835185+00:00
-- url     : https://prove2.me/submissions/c06fe977-bb12-4934-966c-72abedd3f956

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_11.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightActionIdentities
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_b5.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexCoordinatesExistAtInfinityStatement
import Definitions.hex_cd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMapStatement
import Definitions.hex_ac.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowthStatement
import Definitions.hex_00.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDensityFromBoxVolumeGrowthStatement
import Definitions.hex_2e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodSetCompactLinearlyIndependentStatement
import Definitions.hex_21.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCompactSetDensityBoundedStatement
import Definitions.hex_59.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnitsStatement
import Definitions.hex_4b.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHermitianScalingByUnitsStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesArchimedeanHaarStatement
import Definitions.hex_61.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPushforwardHermitianMeasureStatement
import Definitions.hex_5f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzArchContinuousIntegrableStatement
import Definitions.hex_9c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenLE
import Definitions.hex_d7.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilMeasure
import Theorems.hex_7b.hex_e7.Thm_GlobalTheory_CompanionTheory_SW_Core_StdChar_main
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_CompanionTheory_SW_FD_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_d1.hex_7f.Thm_UpperTheory_Reformulated_B_Yhb9_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf
theorem _root_.solution {V H : Type} [MeasurableSpace V] [MeasurableSpace H] {μ : Measure V} {ν : Measure H} {q : V → H}
    {T : V → V} {τ : H → H} (hT : MeasurableEmbedding T) (hτ : Measurable τ) (hq : ∀ X, q (T X) = τ (q X))
    {a c : ℝ≥0} (ha : a ≠ 0) (hμ : μ.map T = a • μ) (hν : ν.map τ = c • ν) {S : Set V} {C : ℝ≥0∞}
    (h : DenLE μ ν q S C) : DenLE μ ν q (T '' S) (((a⁻¹ * c : ℝ≥0) : ℝ≥0∞) * C) :=
  _root_.UpperTheory.Reformulated.B.Yhb9.main hT hτ hq ha hμ hν h
end GlobalTheory.CompanionTheory.WhitFree.AvgInf
