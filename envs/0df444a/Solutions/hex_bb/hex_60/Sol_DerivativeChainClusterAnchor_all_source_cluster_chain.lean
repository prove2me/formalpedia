-- Prove2me | solution 1 for DerivativeChainClusterAnchor.all_source_cluster_chain
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:35:31.606928+00:00
-- url     : https://prove2.me/submissions/d7ae56bf-a62e-4c6c-992d-e069c952b507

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

theorem all_source_cluster_chain (n : ℕ) (a : Fin (n+1) → ℂ) (c : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hsource : ∀ i, ‖a i-c‖ ≤ ε) :
    ∃ z : Fin (n+1) → ℂ, DerivativeChainPrivate.IsChain a z ∧ chainCost z ≤ Real.sqrt (n:ℝ)*ε := by
  simpa only [Nat.add_sub_cancel] using baseline_complete_chain_radius (by omega : 0 < n+1) a c ε hε hsource

end
end DerivativeChainClusterAnchor

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainPrefixLaws
open DerivativeChainClusterAnchor

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) (c : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hsource : ∀ i, ‖a i-c‖ ≤ ε) :
    ∃ z : Fin (n+1) → ℂ, DerivativeChainPrivate.IsChain a z ∧ chainCost z ≤ Real.sqrt (n:ℝ)*ε := by
  exact DerivativeChainClusterAnchor.all_source_cluster_chain n a c ε hε hsource
