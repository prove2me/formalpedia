-- Prove2me | solution 2 for RootFieldNumerics.M5.degFl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:35.489344+00:00
-- url     : https://prove2.me/submissions/669c1ba8-e931-49e2-a24d-f039d4df9d82

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.M5
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
theorem solution (G : RP Ψ N) : degFl G = (-1) ^ dimFl Ψ N * alt rho G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
