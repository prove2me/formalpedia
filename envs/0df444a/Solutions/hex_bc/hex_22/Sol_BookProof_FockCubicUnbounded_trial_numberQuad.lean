-- Prove2me | solution 1 for BookProof.FockCubicUnbounded.trial_numberQuad
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T11:53:50.258547+00:00
-- url     : https://prove2.me/submissions/39f7cea8-499c-4e0d-a310-512d5d2386e8

-- Generated from ChapterFockCubicUnbounded.lean — solution of BookProof.FockCubicUnbounded.trial_numberQuad
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Theorems.hex_e3.hex_b6.Thm_BookProof_FockCubicUnbounded_confAt_injective
import Theorems.hex_cd.hex_cb.Thm_BookProof_FockCubicUnbounded_confNumber_confAt
import Theorems.hex_7a.hex_e4.Thm_BookProof_FockCubicUnbounded_trial_support_subset
import Theorems.hex_c2.hex_fa.Thm_BookProof_FockCubicUnbounded_trial_at_n
import Theorems.hex_0a.hex_38.Thm_BookProof_FockCubicUnbounded_trial_at_n3
import Theorems.hex_76.hex_49.Thm_BookProof_FockOneParticleGap_confEnergy_one
import Theorems.hex_8b.hex_8c.Thm_BookProof_FockOneParticleGap_dGamma_diagCol_apply
import Theorems.hex_45.hex_cf.Thm_BookProof_FockSecondQuantization_inner_toLp_of_subset
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_ef.hex_6a.Def_ChapterTempleSeparationNecessary
open BookProof.FockCubicUnbounded



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.TempleSeparationNecessary

set_option maxHeartbeats 1000000 in
theorem solution (k n : ℕ) (c : ℝ) :
    numberQuad (trial k n c) = (n : ℝ) + ((n : ℝ) + 3) * c ^ 2 := by

  classical
  have hne : confAt k n ≠ confAt k (n + 3) := by
    intro h
    have := confAt_injective k h
    omega
  have hcoord : ∀ γ : Conf, dGamma numberCol (trial k n c) γ
      = ((confNumber γ : ℝ) : ℂ) * trial k n c γ := by
    intro γ
    rw [numberCol, dGamma_diagCol_apply, confEnergy_one]
  have hinner := inner_toLp_of_subset (trial_support_subset k n c)
    (dGamma numberCol (trial k n c))
  have hsum : (inner ℂ (toLp (trial k n c)) (toLp (dGamma numberCol (trial k n c))) : ℂ)
      = (((n : ℝ) + ((n : ℝ) + 3) * c ^ 2 : ℝ) : ℂ) := by
    rw [hinner, Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
      hcoord, hcoord, trial_at_n, trial_at_n3, confNumber_confAt, confNumber_confAt]
    push_cast
    simp [Complex.conj_ofReal]
    ring
  have := congrArg Complex.re hsum
  simpa [numberQuad, ← Complex.ofReal_pow] using this
