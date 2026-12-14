-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.mem_ordFrom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:19.907187+00:00
-- url     : https://prove2.me/submissions/f6904fb4-bc39-4057-9af3-196f03cf4e81

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Definitions.hex_c3.hex_83.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Chains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
variable [LinearOrder ι]
theorem solution {n : ℕ} {s : ι} {j : Fin (n + 1) → ι} : j ∈ ordFrom s ↔ StrictMono j ∧ s ≤ j 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
