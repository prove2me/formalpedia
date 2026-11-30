-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_monomial_c895de096c94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:05.043128+00:00
-- url     : https://prove2.me/submissions/ab5daddd-694e-4879-b6fd-086098d5aed5

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (b : Ψ × Fin N →₀ ℕ) (a : ℚ) :
    blockInt Ψ N j (monomial b a) = ∑ w ∈ Finset.univ.filter (IsBlockPerm Ψ N j),
      weylSign Ψ N w * (if Finsupp.mapDomain (weylAct Ψ N w) b = rhoBlock Ψ N j then a else 0) := by
  unfold blockInt
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_smul, rename_monomial, coeff_monomial, smul_eq_mul]
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
