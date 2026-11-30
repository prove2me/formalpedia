-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Auxfm___sgl_33fbc1b62eea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:13.146894+00:00
-- url     : https://prove2.me/submissions/0a71c3be-0472-42a5-aa8f-153962204d26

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
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (p q : ℕ) (c : K.X p q) : Φ φ (K.sgl p q c) = L.sgl p q (φ.f p q c) := by
  funext a b
  change φ.f a b (K.sgl p q c a b) = _
  by_cases h : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := h; rw [K.sgl_self, L.sgl_self]
  · rw [K.sgl_ne _ (not_and_or.mp h), L.sgl_ne _ (not_and_or.mp h), map_zero]
end CrystallineSemistableComparison.Auxfm
