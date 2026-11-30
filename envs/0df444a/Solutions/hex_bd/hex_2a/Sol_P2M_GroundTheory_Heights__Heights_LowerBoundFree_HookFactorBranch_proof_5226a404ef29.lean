-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HookFactorBranch_proof_5226a404ef29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:43:21.670382+00:00
-- url     : https://prove2.me/submissions/59304e3a-61f5-4fd9-a347-6430d7fac2b8

import Mathlib
import Definitions.hex_5f.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHookFactorBranch
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_be.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHookFactorBranch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace HookFactorBranch
theorem _root_.solution (hV : VandermondeBranch.Statement) : HookFactorBranch.Statement := by
  intro j u
  set v : Fin j → ℚ := fun r => (u r : ℚ) with hv
  set P : ℚ := ∏ r, ((u r).factorial : ℚ) with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
  have key := hV j v
  have hterm : ∀ p, (if 0 < u p ∧ ∀ q, u q ≠ u p - 1 then hookFactor (Function.update u p (u p - 1))
      else 0) = v p * (Matrix.vandermonde (Function.update v p (v p - 1))).det / P := by
    intro p
    split_ifs with h
    · obtain ⟨hp, -⟩ := h
      have hcast : (fun r => ((Function.update u p (u p - 1) r : ℕ) : ℚ)) =
          Function.update v p (v p - 1) := by
        funext r
        by_cases hr : r = p
        · subst hr
          simp [hv, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp.ne')]
        · simp [hr, hv]
      have hprod : (u p : ℚ) * ∏ r, ((Function.update u p (u p - 1) r).factorial : ℚ) = P := by
        rw [hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ p), Function.update_self, ← mul_assoc,
          ← Nat.cast_mul, Nat.mul_factorial_pred hp.ne']
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      have hup : (u p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      unfold hookFactor
      rw [hcast, ← hprod, mul_div_mul_left _ _ hup]
    · by_cases hp : u p = 0
      · simp [hv, hp]
      · push Not at h
        obtain ⟨q, hq⟩ := h (Nat.pos_of_ne_zero hp)
        have hqp : q ≠ p := by
          rintro rfl
          omega
        have hdet : (Matrix.vandermonde (Function.update v p (v p - 1))).det = 0 := by
          refine Matrix.det_vandermonde_eq_zero_iff.mpr ⟨q, p, ?_, hqp⟩
          rw [Function.update_of_ne hqp, Function.update_self]
          simp only [hv, hq]
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp), Nat.cast_one]
        rw [hdet, mul_zero, zero_div]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.sum_div, key]
  unfold hookFactor
  ring
end HookFactorBranch
end GroundTheory.Heights₂.Heights.LowerBoundFree
