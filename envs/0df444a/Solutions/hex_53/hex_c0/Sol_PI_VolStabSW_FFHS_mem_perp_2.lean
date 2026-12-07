-- Prove2me | solution 2 for PI.VolStabSW.FFHS.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:46.679649+00:00
-- url     : https://prove2.me/submissions/bce29fad-cae1-447e-b583-59302722a43b

import Mathlib
import Definitions.hex_6d.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFF
import Definitions.hex_bd.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFHS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.FFHS
open Module
variable {K : Type} [Field K] {σ : K →+* K}
variable {V : Type} [AddCommGroup V] [Module K V] {h : V → V → K}
theorem solution (hs : IsSq σ h) (e w : V) : w ∈ perp hs e ↔ h e w = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
