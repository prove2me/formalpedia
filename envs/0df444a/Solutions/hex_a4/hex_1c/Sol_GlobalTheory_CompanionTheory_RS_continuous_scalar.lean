-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.continuous_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:54:16.498331+00:00
-- url     : https://prove2.me/submissions/462fe9d9-1af0-4e2b-92ce-9fa4c5622a9f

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
theorem solution : Continuous fun a : 𝔸[ℚ] => Matrix.scalar (Fin 2) a := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i = j
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_pos h]
    exact continuous_id
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_neg h]
    exact continuous_const
