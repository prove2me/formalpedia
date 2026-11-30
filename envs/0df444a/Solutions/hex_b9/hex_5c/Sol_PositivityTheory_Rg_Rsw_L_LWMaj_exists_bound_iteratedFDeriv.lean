-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.exists_bound_iteratedFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:02:58.36581+00:00
-- url     : https://prove2.me/submissions/75ba5343-5ae7-48c5-bb28-129342b93178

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
theorem _root_.solution (ρ : ContDiffBump (0 : Z)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k ρ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (ρ.contDiff (n := (k : ℕ∞)).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (ρ.hasCompactSupport.iteratedFDeriv k)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
end PositivityTheory.Rg.Rsw.L.LWMaj
