-- Prove2me | solution 1 for GlobalTheory.LogCris.Mor.pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:39:23.651323+00:00
-- url     : https://prove2.me/submissions/7573efe3-aeaf-49c9-ad36-e1581547f20d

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
namespace Mor
theorem _root_.solution {b' : Base} {L' : b'.Fun} {σ : b.R →+* b'.R} (M : Mor L L' σ) (n : ℕ) :
    M.pull n = M.catMor.pull n := rfl
end Mor
end GlobalTheory.LogCris
