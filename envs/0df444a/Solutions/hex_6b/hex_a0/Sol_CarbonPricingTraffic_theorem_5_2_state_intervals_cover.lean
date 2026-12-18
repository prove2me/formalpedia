-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_state_intervals_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:29:43.755485+00:00
-- url     : https://prove2.me/submissions/749196d5-db35-4d4f-80fd-2a0d156ddf77

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_lemma_5_3
import Theorems.hex_be.hex_f3.Thm_CarbonPricingTraffic_lemma_5_4_structure
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable

namespace CarbonPricingTraffic.CV52

theorem main (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) :
    (∃ x, x ∈ N.WEq hN t) ∧
      ∀ x ∈ N.WEq hN t,
        t ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x) ∧
        ∃ lo ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x),
          N.stateInterval hN (N.activeSupport x t) (N.activeParts x) = Set.Ici lo ∨
            ∃ hi ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x),
              N.stateInterval hN (N.activeSupport x t) (N.activeParts x) = Set.Icc lo hi := by
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨z, _, _, hz⟩ := lemma_5_2_qp_solvable N hN t ht
    exact ⟨z.1, hz⟩
  · obtain ⟨π, _, hπ⟩ := (lemma_5_3 N hN (N.activeSupport x t) (N.activeParts x)).2.2 t ht x hx
    have hmem : t ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x) := ⟨x, π, hπ⟩
    exact ⟨hmem, (lemma_5_4_structure N hN _ _).2.1 ⟨t, hmem⟩⟩

end CarbonPricingTraffic.CV52

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (t : ℝ)
    (ht : 0 ≤ t) :
    (∃ x, x ∈ N.WEq hN t) ∧
      ∀ x ∈ N.WEq hN t,
        t ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x) ∧
        ∃ lo ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x),
          N.stateInterval hN (N.activeSupport x t) (N.activeParts x) = Set.Ici lo ∨
            ∃ hi ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x),
              N.stateInterval hN (N.activeSupport x t) (N.activeParts x) = Set.Icc lo hi :=
  CarbonPricingTraffic.CV52.main N hN t ht
