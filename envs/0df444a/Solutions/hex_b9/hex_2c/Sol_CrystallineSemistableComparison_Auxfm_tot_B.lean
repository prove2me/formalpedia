-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.tot_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:00.870659+00:00
-- url     : https://prove2.me/submissions/fba8cc66-97b7-491f-8bee-cd9ef3ea2366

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
theorem _root_.solution {n : ℕ} (x : K.tot.X n) : x ∈ K.tot.B n ↔ x.1 ∈ Bf K n := by
  cases n with
  | zero =>
    change x ∈ (⊥ : Submodule R _) ↔ x.1 ∈ (⊥ : Submodule R _)
    simp only [Submodule.mem_bot]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  | succ n =>
    change x ∈ LinearMap.range _ ↔ x.1 ∈ (K.T n).map K.D
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨z, hz, e⟩; exact ⟨⟨z, hz⟩, Subtype.ext e⟩
end CrystallineSemistableComparison.Auxfm
