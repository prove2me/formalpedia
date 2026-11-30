-- Prove2me | solution 1 for PositivityTheory.RgHe3.ApproximationSums.sum_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:08:15.476764+00:00
-- url     : https://prove2.me/submissions/198ebba6-87f7-4871-97df-538d8a4a25a3

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_aa.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_ApproximationLemma_ApproximationOfSquareIdentity
import Theorems.hex_69.hex_11.Thm_PositivityTheory_RgHe3_ApproximationSums_split_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.ApproximationSums
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.RgHe3.ApproximationSums
theorem _root_.solution (hSq : SqId) (hE : IsGlRep E) (hU : IsInfUnitary ε E) (x : M) :
    ∑ a, ∑ b, ‖E a b x‖ ^ 2 = 2 * (⟪casimirK ε E x, x⟫_ℂ).re - (⟪casimir E x, x⟫_ℂ).re := by
  obtain ⟨h1, h2, -⟩ := hSq n ε M E hE hU x
  rw [Finset.sum_congr rfl fun a _ => split_sum (ε := ε) (E := E) a x, Finset.sum_add_distrib]
  linarith
end PositivityTheory.RgHe3.ApproximationSums
