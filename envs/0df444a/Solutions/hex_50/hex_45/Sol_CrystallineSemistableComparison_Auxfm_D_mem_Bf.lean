-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.D_mem_Bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:16.521568+00:00
-- url     : https://prove2.me/submissions/4a665642-25a6-4054-a4fd-e9ba65f219f6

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
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution {n : ℕ} {z : ∀ p q, K.X p q} (hz : z ∈ K.T n) : K.D z ∈ Bf K (n + 1) := by
  show _ ∈ (K.T n).map K.D
  exact ⟨z, hz, rfl⟩
end CrystallineSemistableComparison.Auxfm
