-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SupOfOrthonormalSum_proof_3ab3396e0188
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:09:00.825314+00:00
-- url     : https://prove2.me/submissions/55780b67-2304-4d08-bd3d-bcd3d84970b2

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_4c.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PSupOfOrthonormalSum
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
open Finset
namespace GroundTheory.Heights₂.Heights
namespace SupOfOrthonormalSum
theorem _root_.solution : SupOfOrthonormalSum.Statement := by
  intro V _ _ ι _ b p hb c

  have h1 : p (∑ i, c i • b i) ≤ ∑ i, ‖c i‖ := by
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul_eq_mul]
    calc ‖c i‖ * p (b i) ≤ ‖c i‖ * 1 := mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
      _ = ‖c i‖ := mul_one _

  have h2 : (∑ i, ‖c i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖c i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1 : ℝ))
      (fun i => ‖c i‖)
    simpa [Finset.card_univ] using hcs
  have h3 : ∑ i, ‖c i‖ ≤ √(Fintype.card ι : ℝ) * √(∑ i, ‖c i‖ ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le h2
  exact h1.trans h3
end SupOfOrthonormalSum
end GroundTheory.Heights₂.Heights
