-- Prove2me | solution 1 for BookProof.FockCubicQuarticStability.cubic_form_eq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:10:10.723533+00:00
-- url     : https://prove2.me/submissions/ee7110e8-7944-437d-9d68-8376f603731a

-- Generated from ChapterFockCubicQuarticStability.lean — solution of BookProof.FockCubicQuarticStability.cubic_form_eq
import Mathlib
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Theorems.hex_8b.hex_67.Thm_BookProof_FockCubicUnbounded_cubeA_apply
import Theorems.hex_ef.hex_71.Thm_BookProof_FockSecondQuantization_inner_creA_right
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockCubicQuarticStability



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicUnbounded
open BookProof.FockSecondQuantization

set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) (u : FockAlg) :
    (inner ℂ (toLp u) (toLp (cubeA k u)) : ℂ).re
      = 2 * (inner ℂ (toLp (annA k (annA k u))) (toLp (creA k u)) : ℂ).re := by

  have hadd : ∀ a b : FockAlg, toLp (a + b) = toLp a + toLp b := fun a b => map_add toLpL a b
  have hcre : (inner ℂ (toLp u) (toLp (creA k (creA k (creA k u)))) : ℂ)
      = inner ℂ (toLp (annA k (annA k u))) (toLp (creA k u)) := by
    rw [inner_creA_right, inner_creA_right]
  have hann : (inner ℂ (toLp (annA k (annA k u))) (toLp (creA k u)) : ℂ)
      = inner ℂ (toLp (annA k (annA k (annA k u)))) (toLp u) := by
    rw [inner_creA_right]
  have hann' : (inner ℂ (toLp u) (toLp (annA k (annA k (annA k u)))) : ℂ)
      = (starRingEnd ℂ) (inner ℂ (toLp (annA k (annA k u))) (toLp (creA k u))) := by
    rw [hann, inner_conj_symm]
  rw [cubeA_apply, hadd, inner_add_right, Complex.add_re, hcre, hann', Complex.conj_re]
  ring
