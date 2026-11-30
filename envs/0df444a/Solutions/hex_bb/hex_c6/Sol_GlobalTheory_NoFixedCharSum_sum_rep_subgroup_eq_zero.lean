-- Prove2me | solution 1 for GlobalTheory.NoFixedCharSum.sum_rep_subgroup_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T19:08:43.973476+00:00
-- url     : https://prove2.me/submissions/eae3ff91-9346-44e4-8442-9cf7b07cf7b2

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_bc.hex_5b.Def_Formalism_JacquetSubsetSums_SeparationTR
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NoFixedCharSum
namespace GlobalTheory.NoFixedCharSum
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ G V) (N : Subgroup G) [Fintype N]
    (h : ∀ v : V, (∀ n ∈ N, τ n v = v) → v = 0) : ∑ n : N, τ (n : G) = 0 := by
  ext v
  simp only [LinearMap.sum_apply, LinearMap.zero_apply]
  apply h
  intro m hm
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨m, hm⟩ : N)) _ _ ?_
  intro n
  simp [map_mul]
end GlobalTheory.NoFixedCharSum
