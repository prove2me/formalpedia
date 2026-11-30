-- Prove2me | solution 1 for Auto.aux_rv_eLpNorm_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:22:08.444982+00:00
-- url     : https://prove2.me/submissions/d1fdfc22-55b5-4736-a066-8dd29ecf577d

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : ℝ≥0∞) (f : X → ℝ) :
    eLpNorm (fun x ↦ (f x : ℂ)) q μ = eLpNorm f q μ := by
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun x => by simp
