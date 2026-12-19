-- Prove2me | solution 1 for DerivativeChainClusterAnchor.below_sixteen_complete_chain
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:36:35.123008+00:00
-- url     : https://prove2.me/submissions/cc776cd0-2b84-4d36-9d7b-2a8ec055b041

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_5d.hex_fb.Thm_DerivativeChainClusterAnchor_baseline_complete_chain_radius
set_option autoImplicit false
namespace DerivativeChainClusterAnchor
end DerivativeChainClusterAnchor
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainPrefixLaws
namespace DerivativeChainClusterAnchor
noncomputable section

theorem below_sixteen_complete_chain (n : ℕ) (a : Fin (n+1) → ℂ) (hn : n+1 < 16)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hsource : ∀ i, ‖a i-o‖ ≤ R) :
    ∃ z : Fin (n+1) → ℂ, DerivativeChainPrivate.IsChain a z ∧
      chainCost z ≤ Real.sqrt (n:ℝ)*R ∧ (0 < R → chainCost z < 4*R) := by
  obtain ⟨z,hz,hcost⟩ := baseline_complete_chain_radius (by omega : 0 < n+1) a o R hR hsource
  have hcost' : chainCost z ≤ Real.sqrt (n:ℝ)*R := by simpa only [Nat.add_sub_cancel] using hcost
  have hnR : (n:ℝ) ≤ 14 := by exact_mod_cast (by omega : n ≤ 14)
  have hroot : Real.sqrt (n:ℝ) < 4 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg (n:ℝ)]
  exact ⟨z,hz,hcost',fun hpos => hcost'.trans_lt (mul_lt_mul_of_pos_right hroot hpos)⟩

end
end DerivativeChainClusterAnchor

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainPrefixLaws
open DerivativeChainClusterAnchor

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) (hn : n+1 < 16)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hsource : ∀ i, ‖a i-o‖ ≤ R) :
    ∃ z : Fin (n+1) → ℂ, DerivativeChainPrivate.IsChain a z ∧
      chainCost z ≤ Real.sqrt (n:ℝ)*R ∧ (0 < R → chainCost z < 4*R) := by
  exact DerivativeChainClusterAnchor.below_sixteen_complete_chain n a hn o R hR hsource
