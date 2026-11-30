-- Prove2me | solution 1 for LateralTheory.E.LSurjChartPf.bij_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:00.073139+00:00
-- url     : https://prove2.me/submissions/325b4b0e-c777-4efa-9891-f5af6242107a

import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.LSurjChartPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (S : Subalgebra A A') (r : S) :
    Function.Bijective (Localization.awayMap S.val.toRingHom r) ↔ ∀ x : A', ∃ m : ℕ, r.1 ^ m * x ∈ S := by
  rw [Function.Bijective, and_iff_right
    (by exact IsLocalization.map_injective_of_injective _ _ _ Subtype.val_injective),
    Localization.awayMap_surjective_iff]
  constructor
  · intro H x
    obtain ⟨b, m, e⟩ := H x
    refine ⟨m, ?_⟩
    have e' : (b : A') = r.1 ^ m * x := e
    rw [← e']; exact b.2
  · intro H x
    obtain ⟨m, hm⟩ := H x
    exact ⟨⟨_, hm⟩, m, rfl⟩
end LateralTheory.E.LSurjChartPf
