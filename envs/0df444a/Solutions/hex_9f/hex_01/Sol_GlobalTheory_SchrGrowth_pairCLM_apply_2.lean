-- Prove2me | solution 2 for GlobalTheory.SchrGrowth.pairCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:59.88733+00:00
-- url     : https://prove2.me/submissions/95648c0d-4161-43b6-a42f-6602d4a430c0

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
theorem solution {P : V → V → ℝ} (h : IsPairing P) (x y : V) : pairCLM h x y = P x y := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
