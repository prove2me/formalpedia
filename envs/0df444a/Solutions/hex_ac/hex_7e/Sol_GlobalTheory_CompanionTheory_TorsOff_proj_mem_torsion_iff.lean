-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorsOff.proj_mem_torsion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:22:52.840754+00:00
-- url     : https://prove2.me/submissions/8b404b4e-96b9-4811-ba7b-52c6439fa27c

import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_8a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaZeroDivisorJetBound
import Theorems.hex_b5.hex_2e.Thm_GlobalTheory_CompanionTheory_TorsOff_proj_eq_zero_iff
import Theorems.hex_18.hex_93.Thm_GlobalTheory_CompanionTheory_TorsOff_nsmul_proj
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_CompanionTheory_TorsOff_natCast_smul_map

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorsOff
variable {n g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {θ : (Fin g → ℂ) → ℂ}
  {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)}
namespace GlobalTheory.CompanionTheory.TorsOff
theorem _root_.solution (hL : ∀ p, L p ∈ Λ ↔ ∃ k : Fin n → ℤ, p = fun α => (k α : ℝ))
    (m : ℕ) (p : Fin n → ℝ) : proj p ∈ torusTorsion n m ↔ (m : ℂ) • L p ∈ Λ := by
  change m • proj p = 0 ↔ _
  rw [nsmul_proj, natCast_smul_map, hL, proj_eq_zero_iff]
end GlobalTheory.CompanionTheory.TorsOff
