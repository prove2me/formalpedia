-- Prove2me | solution 2 for ReciprocityTheory.AnForm.P.cellMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:47:23.627102+00:00
-- url     : https://prove2.me/submissions/a308752a-c665-4d1b-9cd5-901901544527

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
theorem solution (N : ℕ) (z : Pairs N → ℂ) :
    cellMat N z = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • zMat N z ^ k := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
