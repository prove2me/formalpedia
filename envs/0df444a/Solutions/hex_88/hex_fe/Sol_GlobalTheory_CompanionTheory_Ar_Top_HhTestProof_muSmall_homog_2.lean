-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.muSmall_homog
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T11:58:57.955146+00:00
-- url     : https://prove2.me/submissions/36ea7697-0236-4a40-b68c-e93769042f39

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_0d.hex_98.Thm_P2M_RootFieldNumerics_TF_mu_homog__ed5c5be973e4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
theorem _root_.solution (j : ℕ) : (muSmall j : RP Ψ N).IsHomogeneous 1 := by
  first
  | exact (P2M_RootFieldNumerics_TF_mu_homog__ed5c5be973e4 j)
  | (intros; exact (P2M_RootFieldNumerics_TF_mu_homog__ed5c5be973e4 j))
  | (apply P2M_RootFieldNumerics_TF_mu_homog__ed5c5be973e4 <;> first | assumption | infer_instance)
