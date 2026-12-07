-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.T0.upMk_apply_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:37:05.462887+00:00
-- url     : https://prove2.me/submissions/707a64f3-fdbf-410e-b5ef-c19e7869e27e

import Definitions.hex_2e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormLineSectionPow
import Definitions.hex_9b.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UpMkApplyInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
theorem solution {D N : ℕ} (ab : (Fin (D + 2) →₀ ℕ) × (Option (Fin (D + 2) × Fin (N + 1)) →₀ ℕ))
    (p : Fin (D + 2) × Fin (N + 1)) : upMk ab (Sum.inl p) = ab.2 (some p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
