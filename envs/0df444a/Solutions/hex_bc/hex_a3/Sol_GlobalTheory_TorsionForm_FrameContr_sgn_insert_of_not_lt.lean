-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.sgn_insert_of_not_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:27.201273+00:00
-- url     : https://prove2.me/submissions/63ce2bc1-6b53-484b-8a2d-f61d97c49fd2

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Theorems.hex_c8.hex_63.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_not_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution {k i : Fin m} {S : Finset (Fin m)} (h : ¬ k < i) :
    sgn i (insert k S) = sgn i S := by
  have := sgn_erase_of_not_lt (l := i) (S := insert k S) h
  by_cases hk : k ∈ S
  · rw [Finset.insert_eq_of_mem hk]
  · rw [Finset.erase_insert hk] at this; exact this.symm
end GlobalTheory.TorsionForm.FrameContr
