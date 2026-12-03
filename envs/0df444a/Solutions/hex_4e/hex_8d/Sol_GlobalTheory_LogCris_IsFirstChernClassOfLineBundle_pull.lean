-- Prove2me | solution 1 for GlobalTheory.LogCris.IsFirstChernClassOfLineBundle.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:19.61509+00:00
-- url     : https://prove2.me/submissions/8c423c87-fb36-425a-9d18-150c6106ed87

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.LogCris
variable {b : Base} (L : b.Fun)
variable {L}
namespace GlobalTheory.LogCris
namespace IsFirstChernClassOfLineBundle
theorem _root_.solution {b' : Base} {L' : b'.Fun} {σ : b.R →+* b'.R} (M : Mor L L' σ) {E : LB L} {z : H L 2}
    (hz : IsFirstChernClassOfLineBundle E z) : IsFirstChernClassOfLineBundle (E.pull M) (M.pull 2 z) := by
  obtain ⟨u, ℓ, hu, hℓ, rfl⟩ := hz
  exact ⟨fun φ => u (M.map φ), M.catMor.pullZ 2 ℓ, fun φ => hu (M.map φ), fun s => hℓ (s ⋙ M.functor), rfl⟩
end IsFirstChernClassOfLineBundle
end GlobalTheory.LogCris
