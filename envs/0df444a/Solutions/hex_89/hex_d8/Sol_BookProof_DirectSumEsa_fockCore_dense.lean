-- Prove2me | solution 1 for BookProof.DirectSumEsa.fockCore_dense
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T07:51:38.421768+00:00
-- url     : https://prove2.me/submissions/f2fb839a-b1e8-4776-8c0e-b45a5df25178

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Theorems.hex_ef.hex_ab.Thm_BookProof_NavierStokesFlow_FockContinuum_boundedEnergyCore_dense
import Theorems.hex_68.hex_7e.Thm_BookProof_DirectSumEsa_dsCore_dense
-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.fockCore_dense
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]


theorem solution {w : ℝ → ℝ} (hw : Measurable w) :
    Dense ((fockCore w : Submodule ℂ fockSpace) : Set fockSpace) := by
  apply BookProof.DirectSumEsa.dsCore_dense
  intro n
  exact BookProof.NavierStokesFlow.FockContinuum.boundedEnergyCore_dense _
    (Finset.univ.measurable_sum fun k _ => hw.comp (measurable_pi_apply k))

