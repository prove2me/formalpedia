-- Prove2me | solution 2 for Formalism.FrobeniusOrbits.Discr.th_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:59.848738+00:00
-- url     : https://prove2.me/submissions/f3562d63-6aa6-45e4-8dc6-3351bd44390f

import Mathlib
import Definitions.hex_34.hex_b0.Def_Formalism_FrobeniusOrbits_DiscrMaximalRealCyclotomic
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.FrobeniusOrbits.Discr
variable {K : Type*} [Field K] [NumberField K] {e : ℕ} {z : K}
theorem solution (z : K) : ((th z : ℚ⟮z + z⁻¹⟯) : K) = z + z⁻¹ := by 
  rfl
