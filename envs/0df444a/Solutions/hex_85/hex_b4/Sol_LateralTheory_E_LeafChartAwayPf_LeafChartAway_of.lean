-- Prove2me | solution 1 for LateralTheory.E.LeafChartAwayPf.LeafChartAway_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:09.881486+00:00
-- url     : https://prove2.me/submissions/c3cd5699-d8fc-42fb-b3c2-039e4b40640d

import Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
import Definitions.hex_db.hex_d7.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartAwayPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartAwayPf
namespace LateralTheory.E.LeafChartAwayPf
theorem _root_.solution : LateralTheory.E.LeafChartPf.LeafChartAway := by
  intro X Y B _ j _ I g hj
  let f := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))
  have hf : ∀ y : Spec (CommRingCat.of (Localization.Away g)),
      f y = PrimeSpectrum.comap (algebraMap B (Localization.Away g)) y := fun _ => rfl
  refine ⟨f ≫ j, inferInstance, ?_, ?_, ?_⟩
  · rintro _ ⟨y', rfl⟩
    exact ⟨f y', rfl⟩
  · intro y hy
    have hmem : (show PrimeSpectrum B from y) ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away g))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hy
    obtain ⟨y', hy'⟩ := hmem
    refine ⟨y', ?_⟩
    show j (f y') = j y
    exact congrArg j ((hf y').trans hy')
  · intro y'
    change j (f y') ∈ Y ↔ _
    rw [hj, hf, Ideal.map_le_iff_le_comap]
    rfl
end LateralTheory.E.LeafChartAwayPf
