-- Prove2me | solution 2 for GaussValuationUniqueness.sac_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:07.440713+00:00
-- url     : https://prove2.me/submissions/b8a99743-f7ff-4b6d-90f5-5ea88cf28c38

import Definitions.hex_1d.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtLeafSt
import Definitions.hex_75.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GaussHeights_GaussUniqueness_GaussUniquenessStatements_GaussUniquenessLemmas_KernelLineArguments_ExistsSmulOfLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GaussValuationUniqueness
open ReciprocityTheory.ChartRestriction.G.T0
theorem solution {α : Type*} {n : ℕ} (i : Fin (n + 1)) (x : α) (f : Fin n → α)
    (k : Fin n) : Fin.succAboveCases (α := fun _ => α) i x f (i.succAbove k) = f k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
