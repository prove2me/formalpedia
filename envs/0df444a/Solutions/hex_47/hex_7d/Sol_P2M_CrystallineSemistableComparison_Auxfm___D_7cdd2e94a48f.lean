-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:11.910231+00:00
-- url     : https://prove2.me/submissions/778fdc46-c622-4b4f-bb8f-ca9e557a9763

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R]
variable (K : DCx.{w} R)
variable {K} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (x : ∀ p q, K.X p q) : Φ φ (K.D x) = L.D (Φ φ x) := by
  funext p q
  change φ.f p q (K.D x p q) = L.D (fun p q => φ.f p q (x p q)) p q
  rcases p with _ | p <;> rcases q with _ | q <;> simp [DCx.D_apply, DCx.Dh, DCx.Dv, φ.ch, φ.cv]
end CrystallineSemistableComparison.Auxfm
