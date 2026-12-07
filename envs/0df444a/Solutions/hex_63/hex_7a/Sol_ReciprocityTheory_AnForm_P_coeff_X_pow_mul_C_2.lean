-- Prove2me | solution 2 for ReciprocityTheory.AnForm.P.coeff_X_pow_mul_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:19.156576+00:00
-- url     : https://prove2.me/submissions/c4b77a7d-8091-4118-ac7f-5e5667abc35e

import Definitions.hex_2a.hex_f3.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensA
import Definitions.hex_17.hex_04.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Polynomial Matrix
noncomputable section
theorem solution (a : ℂ) (k n : ℕ) : (X ^ k * C a).coeff n = if n = k then a else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
