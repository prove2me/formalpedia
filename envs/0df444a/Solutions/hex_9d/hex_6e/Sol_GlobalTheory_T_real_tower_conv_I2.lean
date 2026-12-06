-- Prove2me | solution 1 for GlobalTheory.T.real_tower_conv_I2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:31:39.147481+00:00
-- url     : https://prove2.me/submissions/3350fab3-e050-4e0c-9db0-f3e5ff7c3b31

import Mathlib
import Definitions.hex_57.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_14.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2Statement
import Theorems.hex_d2.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Top_real_tower_convergence_I2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
theorem solution : PB.AgreementPos → PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (R : RealTower T), T.Conv II ∧ T.I2 II := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.real_tower_convergence_I2 | exact GlobalTheory.CompanionTheory.Ar.Top.real_tower_convergence_I2 | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.real_tower_convergence_I2 <;> assumption)
