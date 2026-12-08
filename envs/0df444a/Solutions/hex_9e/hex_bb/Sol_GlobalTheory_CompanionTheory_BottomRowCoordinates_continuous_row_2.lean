-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BottomRowCoordinates.continuous_row
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:17:37.709219+00:00
-- url     : https://prove2.me/submissions/1e1c1146-7014-496b-ae96-169f08556e7a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates
theorem solution (ξ : Fin 2 → ℚ) : Continuous (Ad3.R.row ξ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Ad3.R.row; first | fun_prop | continuity | measurability | simp_all | aesop)
