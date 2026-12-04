-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_prod_vandForm_4e2aece23814
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:34.656915+00:00
-- url     : https://prove2.me/submissions/3953c395-f14d-4fff-ae6c-73fe6d14a9f7

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
import Theorems.hex_b6.hex_12.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_vandForm_3c28475cdf20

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution :
    ∏ i : Fin (vandCount Ψ N j), linForm Ψ N (vandForm Ψ N j ((Fintype.equivFin (VandPair Ψ N j)).symm i)) =
      vandBlocks Ψ N j := by
  refine (Equiv.prod_comp (Fintype.equivFin (VandPair Ψ N j)).symm
    (fun t => linForm Ψ N (vandForm Ψ N j t))).trans ?_
  have hB : ∏ x : Ψ × {ab : Fin N × Fin N // ab.1 < ab.2 ∧ ((ab.1 : ℕ) < j ↔ (ab.2 : ℕ) < j)},
      (X (x.1, x.2.1.1) - X (x.1, x.2.1.2) : RootPoly Ψ N) =
      ∏ t : VandPair Ψ N j, linForm Ψ N (vandForm Ψ N j t) :=
    Fintype.prod_equiv (vandPairEquiv Ψ N j) _ (fun t => linForm Ψ N (vandForm Ψ N j t))
      (fun x => (linForm_vandForm Ψ N j (vandPairEquiv Ψ N j x)).symm)
  rw [← hB]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Finset.prod_subtype (p := fun ab : Fin N × Fin N => ab.1 < ab.2 ∧ ((ab.1 : ℕ) < j ↔ (ab.2 : ℕ) < j))
    (Finset.univ.filter (fun ab : Fin N × Fin N => ab.1 < ab.2 ∧ ((ab.1 : ℕ) < j ↔ (ab.2 : ℕ) < j)))
    (fun ab => by simp) (fun ab => (X (τ, ab.1) - X (τ, ab.2) : RootPoly Ψ N))]
end GroundTheory.Heights₂.Heights.LowerBoundFree
