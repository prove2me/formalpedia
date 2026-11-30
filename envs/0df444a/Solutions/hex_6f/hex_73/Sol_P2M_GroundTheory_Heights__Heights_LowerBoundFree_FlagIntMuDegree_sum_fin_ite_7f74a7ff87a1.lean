-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_sum_fin_ite_7f74a7ff87a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:51.864584+00:00
-- url     : https://prove2.me/submissions/9fd64b92-abb1-422c-b7c1-9499a2e03c67

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_bc.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree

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
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
theorem _root_.solution (j : ℕ) (hj : j ≤ N) :
    (∑ i : Fin N, if (i : ℕ) < j then N - j else 0) = j * (N - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then N - j else 0) N, ← Finset.sum_filter,
    show (Finset.range N).filter (· < j) = Finset.range j by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
