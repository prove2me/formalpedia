-- Prove2me | solution 1 for BookProof.FockCubicUnbounded.trial_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T11:53:49.090319+00:00
-- url     : https://prove2.me/submissions/fe88e3d8-a5c4-4278-aeaa-67c4a649f49f

-- Generated from ChapterFockCubicUnbounded.lean — solution of BookProof.FockCubicUnbounded.trial_norm_sq
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Theorems.hex_e3.hex_b6.Thm_BookProof_FockCubicUnbounded_confAt_injective
import Theorems.hex_7a.hex_e4.Thm_BookProof_FockCubicUnbounded_trial_support_subset
import Theorems.hex_c2.hex_fa.Thm_BookProof_FockCubicUnbounded_trial_at_n
import Theorems.hex_0a.hex_38.Thm_BookProof_FockCubicUnbounded_trial_at_n3
import Theorems.hex_45.hex_cf.Thm_BookProof_FockSecondQuantization_inner_toLp_of_subset
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_ef.hex_6a.Def_ChapterTempleSeparationNecessary
open BookProof.FockCubicUnbounded



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockSecondQuantization
open BookProof.TempleSeparationNecessary

set_option maxHeartbeats 1000000 in
theorem solution (k n : ℕ) (c : ℝ) : ‖toLp (trial k n c)‖ ^ 2 = 1 + c ^ 2 := by

  classical
  have hne : confAt k n ≠ confAt k (n + 3) := by
    intro h
    have := confAt_injective k h
    omega
  have hinner := inner_toLp_of_subset (trial_support_subset k n c) (trial k n c)
  have hsum : (inner ℂ (toLp (trial k n c)) (toLp (trial k n c)) : ℂ)
      = ((1 + c ^ 2 : ℝ) : ℂ) := by
    rw [hinner, Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
      trial_at_n, trial_at_n3]
    push_cast
    simp [Complex.conj_ofReal]
    ring
  have := congrArg Complex.re hsum
  rw [inner_self_eq_norm_sq_to_K] at this
  simpa [← Complex.ofReal_pow] using this
