-- Prove2me | solution 1 for PositivityTheory.RgHe3.SquareIdentity.diff_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:42:30.898073+00:00
-- url     : https://prove2.me/submissions/48a500ce-4a0a-4dc4-9ceb-424cf2d18259

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
import Theorems.hex_88.hex_8b.Thm_PositivityTheory_RgHe3_SquareIdentity_swap_eq
import Theorems.hex_eb.hex_73.Thm_PositivityTheory_RgHe3_SquareIdentity_swap_ne
import Theorems.hex_0e.hex_13.Thm_PositivityTheory_RgHe3_SquareIdentity_casK_re
import Theorems.hex_3c.hex_05.Thm_PositivityTheory_RgHe3_SquareIdentity_cas_re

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
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.SquareIdentity
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.RgHe3.SquareIdentity
theorem _root_.solution (hU : IsInfUnitary ε E) (x : M) :
    (⟪casimirK ε E x, x⟫_ℂ).re - (⟪casimir E x, x⟫_ℂ).re =
      ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), ‖E a b x‖ ^ 2 := by
  rw [cas_re hU, casK_re hU]
  have hsplit : ∀ a, ∑ b, (if ε a = ε b then (1 : ℝ) else -1) * ‖E b a x‖ ^ 2 =
      ∑ b ∈ univ.filter (fun b => ε b = ε a), ‖E b a x‖ ^ 2 -
        ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), ‖E b a x‖ ^ 2 := by
    intro a
    rw [← sum_filter_add_sum_filter_not univ (fun b => ε b = ε a), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun b hb => by rw [if_pos (mem_filter.mp hb).2.symm, one_mul]
    · exact sum_congr rfl fun b hb => by
        rw [if_neg (fun h => (mem_filter.mp hb).2 h.symm)]
        ring
  rw [sum_congr rfl fun a _ => hsplit a, sum_sub_distrib]
  have e1 := swap_eq (ε := ε) (fun a b => ‖E a b x‖ ^ 2)
  have e2 := swap_ne (ε := ε) (fun a b => ‖E a b x‖ ^ 2)
  rw [e1, e2]
  ring
end PositivityTheory.RgHe3.SquareIdentity
