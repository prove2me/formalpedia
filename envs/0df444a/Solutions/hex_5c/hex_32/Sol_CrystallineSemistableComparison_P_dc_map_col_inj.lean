-- Prove2me | solution 1 for CrystallineSemistableComparison.P.dc_map_col_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:12:39.441954+00:00
-- url     : https://prove2.me/submissions/dfc602a1-c04a-464e-995b-f0bb04705f68

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_a5.hex_88.Thm_CrystallineSemistableComparison_Auxfm_inj_mk
import Theorems.hex_b9.hex_2c.Thm_CrystallineSemistableComparison_Auxfm_tot_B
import Theorems.hex_21.hex_9f.Thm_CrystallineSemistableComparison_Auxfm_inj_main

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
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R} (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ), (∀ p q, p + q + 1 = n → SurjUpTo s ((φ.col p).mapH q)) → (∀ p q, p + q = n → InjUpTo s ((φ.col p).mapH q)) → InjUpTo (s ^ (2 * n + 3)) (φ.tot.mapH n) := by
  intro R _ K L φ s n hS hI
  apply CrystallineSemistableComparison.Auxfm.inj_mk
  intro x hx hb
  rw [CrystallineSemistableComparison.Auxfm.tot_B] at hb ⊢
  exact CrystallineSemistableComparison.Auxfm.inj_main φ s n hS hI x.1 x.2 (congrArg Subtype.val hx) hb
end CrystallineSemistableComparison.P
