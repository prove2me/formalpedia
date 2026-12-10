-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.le_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:19:07.228891+00:00
-- url     : https://prove2.me/submissions/f8695ce7-ff3d-40ea-8985-178ac978822f

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b7.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsUnitExtensionOfLogGrowth
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIff
import Definitions.hex_4e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramBoundNearBoundaryStatement
import Definitions.hex_95.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartFrameGrowth
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {y A L : ℝ} {N N' : ℕ} (hA : 0 ≤ A) (hL : 1 ≤ L) (h : y ^ 2 ≤ A * L ^ N) :
    y ≤ (1 + A) * L ^ (N + N') := by
  have h1 : (1 : ℝ) ≤ L ^ (N + N') := one_le_pow₀ hL
  have h2 : L ^ N ≤ L ^ (N + N') := pow_le_pow_right₀ hL (Nat.le_add_right _ _)
  have h3 : y ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have h4 : A * L ^ N ≤ A * L ^ (N + N') := mul_le_mul_of_nonneg_left h2 hA
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Flat
