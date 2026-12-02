-- Prove2me | solution 1 for BookProof.FriedrichsExtension.friedrichs_extension_exists_of_complete_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:11:33.700168+00:00
-- url     : https://prove2.me/submissions/ad51345a-2c1a-441f-8ded-11619d836c14

-- Corrected statement of BookProof.FriedrichsExtension.friedrichs_extension_exists.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/Toolbox/ChapterFriedrichsExtension.lean (Lean 4.28) and timepiece331/BookProof/ChapterFriedrichsExtension/Part2.lean (Lean 4.33.1).
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Theorems.hex_21.hex_3d.Thm_BookProof_FriedrichsExtension_friedrichs_extension_exists_complete
open BookProof.FriedrichsExtension



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution (P : PosSymOp F) [CompleteSpace F] (hdense : Dense (P.dom : Set F)) : ∃ (Dom : Submodule ℂ F) (A : Dom →ₗ[ℂ] F), IsPositiveSelfAdjointExtension P.op A := by
  exact BookProof.FriedrichsExtension.friedrichs_extension_exists_complete (P := P) hdense
