-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.wedge_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:39.486833+00:00
-- url     : https://prove2.me/submissions/8e34e308-ce1d-49ae-ab2b-29f5fa73e9ab

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_bc.hex_37.Thm_GlobalTheory_TorsionForm_sgn_insert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (i : Fin m) (S : Finset (Fin m)) :
    wedge i (Pi.single S (1 : ℂ)) = if i ∈ S then 0 else sgn i S • Pi.single (insert i S) 1 := by
  funext T
  by_cases hS : i ∈ S
  · simp only [hS, if_true, wedge, Pi.zero_apply]
    split_ifs with hT
    · rw [Pi.single_apply, if_neg, mul_zero]
      intro e; exact Finset.notMem_erase i T (e ▸ hS)
    · rfl
  · simp only [hS, if_false, wedge, Pi.smul_apply, smul_eq_mul]
    split_ifs with hT
    · by_cases e : T = insert i S
      · subst e; simp [Finset.erase_insert hS, sgn_insert]
      · have e' : T.erase i ≠ S := fun h => e (by rw [← h, Finset.insert_erase hT])
        simp [Pi.single_apply, e, e']
    · have e : T ≠ insert i S := fun h => hT (h ▸ Finset.mem_insert_self i S)
      simp [Pi.single_apply, e]
end GlobalTheory.ExtFunctor
