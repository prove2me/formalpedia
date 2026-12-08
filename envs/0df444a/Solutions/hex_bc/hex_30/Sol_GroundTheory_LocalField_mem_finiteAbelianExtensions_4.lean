-- Prove2me | solution 4 for GroundTheory.LocalField.mem_finiteAbelianExtensions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:03:09.906985+00:00
-- url     : https://prove2.me/submissions/004e578f-898c-4a7a-b9eb-00b523bef928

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold finiteAbelianExtensions; try unfold FiniteDimensional; try unfold IsAbelianGalois; first | tauto | simp_all | grind | aesop)
