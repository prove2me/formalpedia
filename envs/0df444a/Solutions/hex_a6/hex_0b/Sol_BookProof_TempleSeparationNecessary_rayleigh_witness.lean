-- Prove2me | solution 1 for BookProof.TempleSeparationNecessary.rayleigh_witness
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:10:55.917559+00:00
-- url     : https://prove2.me/submissions/a1f53f33-79c3-417c-95e6-0a68819a9d17

-- Generated from ChapterTempleSeparationNecessary.lean — solution of BookProof.TempleSeparationNecessary.rayleigh_witness
import Mathlib
import Definitions.hex_ef.hex_6a.Def_ChapterTempleSeparationNecessary
import Theorems.hex_71.hex_01.Thm_BookProof_TempleSeparationNecessary_witness_trial
import Definitions.hex_f6.hex_76.Def_ChapterNavierStokesFarisLavineLift
import Definitions.hex_2e.hex_80.Def_ChapterRitzCertificate
open BookProof.TempleSeparationNecessary



noncomputable section


open BookProof.RitzCertificate

set_option maxHeartbeats 1000000 in
theorem solution (M : ℝ) : rayleigh (witness M trial) trial = 0 := by

  rw [rayleigh, witness_trial, inner_zero_right, Complex.zero_re]
