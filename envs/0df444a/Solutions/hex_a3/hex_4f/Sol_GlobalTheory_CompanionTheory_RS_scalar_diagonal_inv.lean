-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.scalar_diagonal_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:55:30.004522+00:00
-- url     : https://prove2.me/submissions/1f704c8f-914b-4bd6-b66f-1cea2df8ab5e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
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
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
theorem solution (z : Jd) : (dg2 z z : G2)⁻¹ = dg2 z⁻¹ z⁻¹ := by 
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg2]
