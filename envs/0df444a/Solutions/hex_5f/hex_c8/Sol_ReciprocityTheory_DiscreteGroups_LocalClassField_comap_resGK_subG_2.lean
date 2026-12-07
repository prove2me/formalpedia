-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.comap_resGK_subG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:46:18.417478+00:00
-- url     : https://prove2.me/submissions/d68dd5d3-8858-4428-8fed-190f529ffb79

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
theorem solution (h : K ≤ L) (L' : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (subG p K L').comap (resGK h) = subG p L L' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
