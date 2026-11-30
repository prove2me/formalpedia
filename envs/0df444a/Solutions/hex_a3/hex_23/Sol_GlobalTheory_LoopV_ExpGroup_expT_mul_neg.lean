-- Prove2me | solution 1 for GlobalTheory.LoopV.ExpGroup.expT_mul_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:34:25.206003+00:00
-- url     : https://prove2.me/submissions/443ed35a-cfec-4786-abde-6f322852af55

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer
import Theorems.hex_e7.hex_f9.Thm_GlobalTheory_LoopV_ExpGroup_pow_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
namespace GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
private theorem expT_eq_exp_of_mem_fil_one [CharZero K] {x : Matrix (Fin N) (Fin N) K}
    (hx : x ∈ fil K N 1) : expT x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero hx le_rfl), expT]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul K]
  push_cast
  rfl
variable [NumberField K]
end GlobalTheory.LoopV.ExpGroup
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.ExpGroup
theorem _root_.solution [CharZero K] {x : Matrix (Fin N) (Fin N) K} (hx : x ∈ fil K N 1) :
    expT x * expT (-x) = 1 := by
  have hn : -x ∈ fil K N 1 := neg_mem hx
  rw [expT_eq_exp_of_mem_fil_one hx, expT_eq_exp_of_mem_fil_one hn]
  exact IsNilpotent.exp_mul_exp_neg_self ⟨N, pow_eq_zero hx le_rfl⟩
end GlobalTheory.LoopV.ExpGroup
