-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.LineProof.g_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:58:23.396203+00:00
-- url     : https://prove2.me/submissions/61989363-d4d5-417f-941a-af676c9f4d65

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaSectionsBoundedStatement
import Definitions.hex_ae.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IteratedDerivBoundGaussianGrowthStatement
import Definitions.hex_9a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterionStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_bc.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtensionStatement
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_43.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasisStatement
import Definitions.hex_fe.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBoundStatement
import Definitions.hex_ef.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMeanStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_b8.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineOfKeyDegree
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_72.hex_53.Thm_GlobalTheory_T_theta_function_archimedean_frame
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.LineProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.Sl.LineProof
theorem _root_.solution {H : Host E} {L : Type} [Field L] [NumberField L] (D : PPData H L) (x : D.B.carrier) (hx : x ≠ 0) :
    1 ≤ D.g := by
  by_contra hg
  have hg0 : D.g = 0 := by omega
  have σ : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨⟨a⟩, hall⟩ := GlobalTheory.T.theta_function_archimedean_frame E H L D σ
  obtain ⟨-, -, hv⟩ := hall a
  obtain ⟨⟨c, hc, -⟩, hc2⟩ := hv x
  have h3 := (hc2 c hc).2 hx
  have : IsEmpty (Fin D.g) := by rw [hg0]; infer_instance
  exact h3 (funext fun i => isEmptyElim i)
end GlobalTheory.CompanionTheory.Ar.Sl.LineProof
