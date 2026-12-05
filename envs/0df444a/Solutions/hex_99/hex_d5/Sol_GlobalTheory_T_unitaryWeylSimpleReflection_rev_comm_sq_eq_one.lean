-- Prove2me | solution 1 for GlobalTheory.T.unitaryWeylSimpleReflection_rev_comm_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:30:34.710073+00:00
-- url     : https://prove2.me/submissions/f803f73a-4d22-4cf3-a42d-eb07f6e30bc3

import Mathlib
import Definitions.hex_38.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylSimpleReflectionRevCommSqEqOne
import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_ad.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylSimpleReflectionRevCommSqEqOneStatement
import Theorems.hex_f7.hex_3b.Thm_GlobalTheory_simpleU_rev_and_sq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (k : Fin (n / 2)), (∀ i, simpleU k i.rev = (simpleU k i).rev) ∧ simpleU k * simpleU k = 1 := by
  first | exact @GlobalTheory.simpleU_rev_and_sq | exact GlobalTheory.simpleU_rev_and_sq | (intros; apply GlobalTheory.simpleU_rev_and_sq <;> assumption)
