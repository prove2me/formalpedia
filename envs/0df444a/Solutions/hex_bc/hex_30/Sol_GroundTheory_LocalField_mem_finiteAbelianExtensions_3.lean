-- Prove2me | solution 3 for GroundTheory.LocalField.mem_finiteAbelianExtensions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:22.405575+00:00
-- url     : https://prove2.me/submissions/e39eb763-813f-4a5f-bc9f-2d65c4eb4404

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open IntermediateField
open scoped commutatorElement
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
omit [IsGalois F Ω]
theorem solution {L : IntermediateField F Ω} :
    L ∈ finiteAbelianExtensions F Ω ↔ FiniteDimensional F L ∧ IsAbelianGalois F L := by 
  exact Iff.rfl
