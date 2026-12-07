-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.sepCount_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:03:19.791145+00:00
-- url     : https://prove2.me/submissions/a9376cc9-1747-43c4-8b24-1ebf0d2e22a6

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_d1.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst
open GlobalTheory.CompanionTheory.Ar.Cmp
theorem solution {Ψ : Type} [Fintype Ψ] {e : ℕ} (N j : ℕ) (w : Fin e → Ψ × Fin N) :
    0 ≤ sepCount N j w := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
