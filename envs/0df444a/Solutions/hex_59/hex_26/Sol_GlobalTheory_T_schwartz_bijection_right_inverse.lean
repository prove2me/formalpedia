-- Prove2me | solution 1 for GlobalTheory.T.schwartz_bijection_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:51.737415+00:00
-- url     : https://prove2.me/submissions/808e178b-a8a4-48b3-93af-8b9ce267108d

import Mathlib
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_fb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverseStatement
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_FrechetOpenMapping_schwartz_exists_inverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (T : SchwartzMap V ℂ →L[ℂ] SchwartzMap W ℂ), Function.Bijective T → ∃ S : SchwartzMap W ℂ →L[ℂ] SchwartzMap V ℂ, ∀ f, T (S f) = f := by
  first | exact @GlobalTheory.FrechetOpenMapping.schwartz_exists_inverse | exact GlobalTheory.FrechetOpenMapping.schwartz_exists_inverse | (intros; apply GlobalTheory.FrechetOpenMapping.schwartz_exists_inverse <;> assumption)
