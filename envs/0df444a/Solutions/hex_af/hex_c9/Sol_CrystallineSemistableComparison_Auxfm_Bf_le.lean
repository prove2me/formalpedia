-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.Bf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:48:50.661956+00:00
-- url     : https://prove2.me/submissions/f6167a87-988e-4773-b878-81f873bdeaa2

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
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution {n : ℕ} {w : ∀ p q, K.X p q} (hw : w ∈ Bf K n) : w ∈ K.T n := by
  cases n with
  | zero => rw [(Submodule.mem_bot R).1 hw]; exact Submodule.zero_mem _
  | succ n => obtain ⟨z, hz, rfl⟩ := hw; exact K.D_mem n z hz
end CrystallineSemistableComparison.Auxfm
