-- Prove2me | solution 1 for LateralTheory.E.CechSqPf.BaseChange_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:23:10.381977+00:00
-- url     : https://prove2.me/submissions/f322d0f0-1a57-4da9-85ee-ec3f143e8286

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
namespace LateralTheory.E.CechSqPf
theorem _root_.solution : BaseChange := by
  intro C D Y' g φ' hgi hgs
  have hp := (isPullback_SpecMap_pushout g φ')
  have hI : IsIntegralHom (Spec.map g) := IsIntegralHom.SpecMap_iff.mpr hgi
  have hS : Surjective (Spec.map g) := ⟨fun x => by
    obtain ⟨Q, hQ, hQc⟩ := hgs x.asIdeal x.isPrime
    refine ⟨⟨Q, hQ⟩, ?_⟩
    rw [Spec.map_base]
    exact PrimeSpectrum.ext hQc⟩
  have hI' : IsIntegralHom (Spec.map (pushout.inr g φ')) := MorphismProperty.of_isPullback (P := @IsIntegralHom) hp hI
  have hS' : Surjective (Spec.map (pushout.inr g φ')) := MorphismProperty.of_isPullback (P := @Surjective) hp hS
  refine ⟨IsIntegralHom.SpecMap_iff.mp hI', fun r hr => ?_⟩
  obtain ⟨y, hy⟩ := hS'.surj ⟨r, hr⟩
  refine ⟨y.asIdeal, y.isPrime, ?_⟩
  have := congrArg PrimeSpectrum.asIdeal hy
  rw [Spec.map_base] at this
  exact this
end LateralTheory.E.CechSqPf
