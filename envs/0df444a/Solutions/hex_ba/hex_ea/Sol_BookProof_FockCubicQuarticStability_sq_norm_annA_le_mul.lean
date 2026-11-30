-- Prove2me | solution 1 for BookProof.FockCubicQuarticStability.sq_norm_annA_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:10:13.177929+00:00
-- url     : https://prove2.me/submissions/2936b4db-1573-416e-bb64-84d8ceb42d0c

-- Generated from ChapterFockCubicQuarticStability.lean — solution of BookProof.FockCubicQuarticStability.sq_norm_annA_le_mul
import Mathlib
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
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
    ‖toLp (annA k u)‖ ^ 2 ≤ ‖toLp u‖ * ‖toLp (creA k (annA k u))‖ := by

  have h1 : (inner ℂ (toLp u) (toLp (creA k (annA k u))) : ℂ)
      = inner ℂ (toLp (annA k u)) (toLp (annA k u)) := by
    rw [inner_creA_right]
  have h2 : ‖(inner ℂ (toLp u) (toLp (creA k (annA k u))) : ℂ)‖
      ≤ ‖toLp u‖ * ‖toLp (creA k (annA k u))‖ := norm_inner_le_norm _ _
  rw [h1, inner_self_eq_norm_sq_to_K] at h2
  simpa [abs_of_nonneg (sq_nonneg ‖toLp (annA k u)‖)] using h2
