-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.D_Bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:34.212495+00:00
-- url     : https://prove2.me/submissions/6ec9b30e-335b-4f42-99de-02d5a4d594d2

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
theorem _root_.solution {n : ℕ} {w : ∀ p q, K.X p q} (hw : w ∈ Bf K n) : K.D w = 0 := by
  cases n with
  | zero => rw [(Submodule.mem_bot R).1 hw, map_zero]
  | succ n => obtain ⟨z, -, rfl⟩ := hw; exact K.DD z
end CrystallineSemistableComparison.Auxfm
