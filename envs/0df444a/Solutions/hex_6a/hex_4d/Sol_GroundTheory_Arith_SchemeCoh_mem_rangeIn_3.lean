-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.mem_rangeIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:14.301391+00:00
-- url     : https://prove2.me/submissions/2b382c76-63b8-4be9-9a4c-58af4f4b1ef6

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Definitions.hex_c3.hex_83.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Chains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory
universe w
variable {ι : Type w}
theorem solution {n : ℕ} {S : Set ι} {j : Fin (n + 1) → ι} : j ∈ rangeIn S ↔ Set.range j ⊆ S := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold rangeIn; try unfold Set.range; first | tauto | simp_all | grind | aesop)
