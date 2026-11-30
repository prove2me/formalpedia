-- Prove2me | solution 1 for MarkovScattering.ParticleRootMass.Classification.weak_blind_iff
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:27:58.375858+00:00
-- url     : https://prove2.me/submissions/eb97ad09-244a-40d9-9949-18173b70cab9

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

private theorem weak_channel : ∀ x : Port, channel (weakSwap x).1 = partnerChannel (channel x.1) := by decide

theorem solution (F : Channel → Mix) :
    (∀ x : Port, F (channel (weakSwap x).1) = F (channel x.1)) ↔
      F .up = F .down ∧ F .chargedLepton = F .neutralLepton := by
  simp only [weak_channel]
  constructor
  · intro h
    constructor
    · simpa [representative_channel,partnerChannel] using h (representative .down)
    · simpa [representative_channel,partnerChannel] using h (representative .neutralLepton)
  · rintro ⟨hq,hl⟩ x
    cases channel x.1 <;> simp [partnerChannel,hq,hl]
