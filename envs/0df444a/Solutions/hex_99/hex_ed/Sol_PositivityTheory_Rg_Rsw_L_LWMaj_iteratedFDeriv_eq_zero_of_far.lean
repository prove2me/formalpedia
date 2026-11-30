-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.iteratedFDeriv_eq_zero_of_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:51:11.833341+00:00
-- url     : https://prove2.me/submissions/6fcbb158-976b-455a-a723-475d209f3b69

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (ρ : ContDiffBump (0 : Z)) (k : ℕ) {x : Z} (hx : ρ.rOut < ‖x‖) :
    iteratedFDeriv ℝ k ρ x = 0 := by
  have hx' : x ∉ tsupport ρ := by
    rw [ρ.tsupport_eq, mem_closedBall, dist_zero_right]
    exact not_le.2 hx
  exact Function.notMem_support.1 fun h => hx' (support_iteratedFDeriv_subset k h)
end PositivityTheory.Rg.Rsw.L.LWMaj
