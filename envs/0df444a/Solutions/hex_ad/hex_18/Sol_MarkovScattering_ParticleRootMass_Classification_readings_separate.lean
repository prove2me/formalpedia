-- Prove2me | solution 1 for MarkovScattering.ParticleRootMass.Classification.readings_separate
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:27:58.236425+00:00
-- url     : https://prove2.me/submissions/45ae6397-315a-4997-835a-3d515770c91d

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

theorem solution : ∀ x y : Port, (∀ k, reading x k = reading y k) → x = y := by decide
