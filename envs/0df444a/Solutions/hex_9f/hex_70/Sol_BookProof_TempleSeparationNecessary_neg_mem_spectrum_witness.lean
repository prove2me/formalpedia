-- Prove2me | solution 1 for BookProof.TempleSeparationNecessary.neg_mem_spectrum_witness
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:10:59.103407+00:00
-- url     : https://prove2.me/submissions/20822f5b-d187-439a-9123-402e28074fd3

-- Generated from ChapterTempleSeparationNecessary.lean — solution of BookProof.TempleSeparationNecessary.neg_mem_spectrum_witness
import Mathlib
import Definitions.hex_ef.hex_6a.Def_ChapterTempleSeparationNecessary
import Theorems.hex_70.hex_c6.Thm_BookProof_TempleSeparationNecessary_other_ne_zero
import Theorems.hex_68.hex_4d.Thm_BookProof_TempleSeparationNecessary_witness_other
import Definitions.hex_2e.hex_80.Def_ChapterRitzCertificate
import Definitions.hex_f6.hex_76.Def_ChapterNavierStokesFarisLavineLift
open BookProof.TempleSeparationNecessary



noncomputable section


open BookProof.RitzCertificate

set_option maxHeartbeats 1000000 in
theorem solution (M : ℝ) : (-M) ∈ spectrum ℝ (witness M trial) := by

  intro hunit
  have hzero : (algebraMap ℝ (E2 →L[ℂ] E2) (-M) - witness M trial) other = 0 := by
    have halg : algebraMap ℝ (E2 →L[ℂ] E2) (-M) = ((-M : ℝ) : ℂ) • (1 : E2 →L[ℂ] E2) := by
      ext y
      simp [Algebra.algebraMap_eq_smul_one]
    rw [halg]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, witness_other]
    exact sub_self _
  obtain ⟨u, hu⟩ := hunit
  have hmul : ((↑u⁻¹ : E2 →L[ℂ] E2) *
      (algebraMap ℝ (E2 →L[ℂ] E2) (-M) - witness M trial)) other = other := by
    rw [← hu, u.inv_mul, ContinuousLinearMap.one_apply]
  rw [ContinuousLinearMap.mul_apply, hzero, map_zero] at hmul
  exact other_ne_zero hmul.symm
