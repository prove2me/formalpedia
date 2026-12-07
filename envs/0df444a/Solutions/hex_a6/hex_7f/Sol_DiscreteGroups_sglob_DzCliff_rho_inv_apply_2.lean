-- Prove2me | solution 2 for DiscreteGroups.sglob.DzCliff.rho_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:57.647408+00:00
-- url     : https://prove2.me/submissions/74863b42-a11d-4afd-b165-e038fe2977c0

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem solution (ρ : Representation ℂ W V) (a : W) (v : V) : ρ a⁻¹ (ρ a v) = v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
