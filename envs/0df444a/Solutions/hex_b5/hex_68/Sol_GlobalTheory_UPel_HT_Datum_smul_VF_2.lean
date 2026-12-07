-- Prove2me | solution 2 for GlobalTheory.UPel.HT.Datum.smul_VF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:14.121848+00:00
-- url     : https://prove2.me/submissions/6fb544f1-933a-4b47-80bf-dfab734ca656

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Definitions.hex_7c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingFw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
theorem solution (x : D.F) (v : D.VF) :
    x • v = (((D.actF x : D.endO) : Module.End ℚ D.VQ) (v : D.VQ) : D.VF) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
