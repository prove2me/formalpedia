-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_proof_cc16ae25d92f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:05:40.364303+00:00
-- url     : https://prove2.me/submissions/c4843cfa-9c29-4199-9b97-417aa5c8b737

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_d9.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PThirdDifferenceConstant
import Theorems.hex_ff.hex_45.Thm_P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_step_zero_of_bounded_cd2f401420eb
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
namespace GroundTheory.Heights₂.Heights
namespace ThirdDifferenceConstant
theorem _root_.solution : ThirdDifferenceConstant.Statement := by
  intro A _ f ⟨C, hC⟩ hf
  have key : ∀ z : A, f z = f 0 := by
    intro z
    have hrec : ∀ n : ℕ, f ((n + 1 + 1) • z) - f ((n + 1) • z) =
        (f ((n + 1) • z) - f (n • z)) + (f (z + z) - 2 * f z + f 0) := by
      intro n
      have h := hf (n • z) z z
      have e1 : (n + 1) • z = n • z + z := succ_nsmul z n
      have e2 : (n + 1 + 1) • z = n • z + z + z := by rw [succ_nsmul, succ_nsmul]
      rw [e2, e1]
      linarith
    have hd : ∀ n : ℕ, f ((n + 1) • z) - f (n • z) =
        (f z - f 0) + n * (f (z + z) - 2 * f z + f 0) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [hrec k, ih]; push_cast; ring
    have hc0 : f (z + z) - 2 * f z + f 0 = 0 := by
      refine ThirdDifferenceConstant.step_zero_of_bounded (f z - f 0) _ (C + C) (fun n => ?_)
      rw [← hd n]
      linarith [abs_sub (f ((n + 1) • z)) (f (n • z)), hC ((n + 1) • z), hC (n • z)]
    have ha : ∀ n : ℕ, f (n • z) = f 0 + n * (f z - f 0) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have := hd k
        rw [hc0, mul_zero, add_zero] at this
        push_cast
        linarith
    have h0 : f z - f 0 = 0 :=
      ThirdDifferenceConstant.step_zero_of_bounded (f 0) _ C (fun n => by rw [← ha n]; exact hC _)
    linarith
  intro x y
  rw [key x, key y]
end ThirdDifferenceConstant
end GroundTheory.Heights₂.Heights
